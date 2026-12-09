import CannasHarness.CodexAIGCChapter26HamiltonianIdeal
import CannasHarness.CodexAIGCChapter26PoissonSigned

/-! §26.1 PDF172:b009: the sign-correct native Lie homomorphism
onto the Hamiltonian ideal; see the explicit sign in PDF117:b001,b006. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch26HamiltonianExact
open VectorField

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "A" => C^∞⟮IE,M; 𝓘(ℝ,ℝ),ℝ⟯

private def poissonUnderlyingLinear (w : SymplecticForm E M) :
    Ch26PoissonFunctions w →ₗ[ℝ] A where
  toFun := Ch26PoissonFunctions.toSmooth
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def signedAmbientLinear (w : SymplecticForm E M) :
    Ch26PoissonFunctions w →ₗ[ℝ] ch26SymplecticSectionSubmodule w :=
  -(ch26HamiltonianAssignLinear w).comp (poissonUnderlyingLinear w)

private theorem signedAmbientLinear_apply (w : SymplecticForm E M)
    (f : Ch26PoissonFunctions w) (p : M) :
    (signedAmbientLinear w f).1 p = -(hamiltonianVector w f.toSmooth p) := by
  change -((ch26HamiltonianAssignLinear w f.toSmooth).1 p) = _
  rw [ch26HamiltonianAssignLinear_apply]

private theorem signedAmbient_mem (w : SymplecticForm E M)
    (f : Ch26PoissonFunctions w) : signedAmbientLinear w f ∈ ch26HamiltonianSectionIdeal w := by
  change -(ch26HamiltonianAssignLinear w f.toSmooth) ∈ (ch26HamiltonianAssignLinear w).range
  exact Submodule.neg_mem _ ⟨f.toSmooth,rfl⟩

/-- The negative generator is a genuine Lie homomorphism onto the
actual Mathlib Hamiltonian ideal. -/
def ch26PoissonToHamiltonian (w : SymplecticForm E M) :
    Ch26PoissonFunctions w →ₗ⁅ℝ⁆ ch26HamiltonianSectionIdeal w where
  toLinearMap := (signedAmbientLinear w).codRestrict (ch26HamiltonianSectionIdeal w).toSubmodule
    (signedAmbient_mem w)
  map_lie' := by
    intro f g
    apply Subtype.ext
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro p
    change (signedAmbientLinear w ⁅f,g⁆).1 p =
      (ch26SymplecticSectionBracket w (signedAmbientLinear w f) (signedAmbientLinear w g)).1 p
    rw [signedAmbientLinear_apply,ch26SymplecticSectionBracket_apply]
    have h (u : Ch26PoissonFunctions w) :
        ⇑(signedAmbientLinear w u).1 = -hamiltonianVector w u.toSmooth :=
      funext (signedAmbientLinear_apply w u)
    rw [h f,h g]
    let F : SmoothHamiltonians E M := ⟨f.toSmooth,f.toSmooth.contMDiff⟩
    let G : SmoothHamiltonians E M := ⟨g.toSmooth,g.toSmooth.contMDiff⟩
    exact ch26NegativeHamiltonianVector_bracket w F G p

/-- The map is the literal negative of the canonical generator on every tangent fiber. -/
theorem ch26PoissonToHamiltonian_apply (w : SymplecticForm E M)
    (f : Ch26PoissonFunctions w) (p : M) :
    (ch26PoissonToHamiltonian w f).1.1 p = -(hamiltonianVector w f.toSmooth p) :=
  signedAmbientLinear_apply w f p

theorem ch26PoissonToHamiltonian_surjective (w : SymplecticForm E M) :
    Function.Surjective (ch26PoissonToHamiltonian w) := by
  intro X
  have hx : X.1 ∈ (ch26HamiltonianAssignLinear w).range := X.2
  obtain ⟨f,hf⟩ := hx
  refine ⟨(-f : A), ?_⟩
  apply Subtype.ext
  change -(ch26HamiltonianAssignLinear w (-f)) = X.1
  rw [map_neg,neg_neg,hf]

/-- Constants as a linear copy of the reals in the native Poisson carrier. -/
def ch26ConstantPoissonLinear (w : SymplecticForm E M) :
    ℝ →ₗ[ℝ] Ch26PoissonFunctions w where
  toFun c := (ContMDiffMap.const c : A)
  map_add' _ _ := by
    apply ContMDiffMap.ext
    intro p
    rfl
  map_smul' _ _ := by
    apply ContMDiffMap.ext
    intro p
    rfl

theorem ch26ConstantPoissonLinear_injective [Nonempty M] (w : SymplecticForm E M) :
    Function.Injective (ch26ConstantPoissonLinear w) := by
  intro a b h
  let p : M := Classical.choice inferInstance
  exact congrArg (fun f : Ch26PoissonFunctions w => f.toSmooth p) h

/-- Exactness in the middle is a verified equality of native linear
kernel and range under connectedness. -/
theorem ch26PoissonToHamiltonian_ker_eq_constants [ConnectedSpace M] (w : SymplecticForm E M) :
    LinearMap.ker (ch26PoissonToHamiltonian w).toLinearMap =
      LinearMap.range (ch26ConstantPoissonLinear w) := by
  ext f
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  let F : SmoothHamiltonians E M := ⟨f.toSmooth,f.toSmooth.contMDiff⟩
  have hiff := hamiltonianVector_eq_zero_iff_constant w F
  constructor
  · intro hz
    have h0 (p : M) : hamiltonianVector w F.1 p = 0 := by
      have h := congrArg (fun X : ch26HamiltonianSectionIdeal w => X.1.1 p) hz
      change (ch26PoissonToHamiltonian w f).1.1 p = 0 at h
      rw [ch26PoissonToHamiltonian_apply] at h
      exact neg_eq_zero.mp h
    obtain ⟨c,hc⟩ := hiff.mp h0
    refine ⟨c, ?_⟩
    apply ContMDiffMap.ext
    intro p
    exact (congrFun hc p).symm
  · rintro ⟨c,hc⟩
    have h0 : ∀ p, hamiltonianVector w F.1 p = 0 := hiff.mpr
      ⟨c, funext fun p => (congrArg (fun k : Ch26PoissonFunctions w => k.toSmooth p) hc).symm⟩
    apply Subtype.ext
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro p
    change (ch26PoissonToHamiltonian w f).1.1 p = 0
    rw [ch26PoissonToHamiltonian_apply]
    exact neg_eq_zero.mpr (h0 p)

/-- The abelian real Lie algebra at the left of the exact sequence. -/

local instance ch26TrivialRealLieRing : LieRing ℝ where
  toAddCommGroup := inferInstanceAs (AddCommGroup ℝ)
  bracket _ _ := 0
  add_lie _ _ _ := by change (0 : ℝ) = 0 + 0; simp
  lie_add _ _ _ := by change (0 : ℝ) = 0 + 0; simp
  lie_self _ := rfl
  leibniz_lie _ _ _ := by change (0 : ℝ) = 0 + 0; simp

local instance ch26TrivialRealLieAlgebra : LieAlgebra ℝ ℝ where
  toModule := inferInstanceAs (Module ℝ ℝ)
  lie_smul r _ _ := by change (0 : ℝ) = r • (0 : ℝ); simp

/-- Constants give the left Lie homomorphism of the sign-correct sequence. -/
def ch26ConstantPoissonLie (w : SymplecticForm E M) :
    ℝ →ₗ⁅ℝ⁆ Ch26PoissonFunctions w where
  toLinearMap := ch26ConstantPoissonLinear w
  map_lie' := by
    intro a b
    apply ContMDiffMap.ext
    intro p
    change (0 : ℝ) = poissonBracket w (fun _ => (a : ℝ)) (fun _ => (b : ℝ)) p
    exact (congrFun (poissonBracket_const_left w a (fun _ => (b : ℝ))) p).symm

/-- The short exact sequence with the ordinary vector-field commutator:
the left Lie map is injective, its range is the middle kernel, and the
right Lie map is onto the actual Hamiltonian ideal. -/
theorem ch26PoissonHamiltonian_shortExact [ConnectedSpace M] (w : SymplecticForm E M) :
    Function.Injective (ch26ConstantPoissonLie w) ∧
      LinearMap.range (ch26ConstantPoissonLie w).toLinearMap =
        LinearMap.ker (ch26PoissonToHamiltonian w).toLinearMap ∧
      Function.Surjective (ch26PoissonToHamiltonian w) :=
  ⟨ch26ConstantPoissonLinear_injective w, (ch26PoissonToHamiltonian_ker_eq_constants w).symm,
    ch26PoissonToHamiltonian_surjective w⟩

#print axioms ch26PoissonToHamiltonian
#print axioms ch26PoissonToHamiltonian_surjective
#print axioms ch26ConstantPoissonLinear_injective
#print axioms ch26PoissonToHamiltonian_ker_eq_constants
#print axioms ch26PoissonHamiltonian_shortExact
end CannasHarness.Smooth.Ch26HamiltonianExact
