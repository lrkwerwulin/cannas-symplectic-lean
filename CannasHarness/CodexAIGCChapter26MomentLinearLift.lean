import CannasHarness.CodexAIGCChapter26FundamentalSymplectic
import CannasHarness.CodexAIGCChapter26HamiltonianIdeal
import CannasHarness.CodexAIGCChapter26PerfectH1

/-! §26.3 PDF174:b003, first part of the proof of Thm 26.2:
the fundamental section is linear and admits the specified vector-space lift
once the native sign for the fundamental bracket is established. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch26MomentExistence
open Ch26HamiltonianExact Ch26Comoment Ch26CEH1
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "A" => C^∞⟮IE,M; IR,ℝ⟯

/-- The actual fundamental fields of a genuine symplectic action, bundled
linearly in the native module of symplectic tangent sections. -/
def fundamentalSymplecticLinear (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (hψ : ψ.IsSymplectic w) : D →ₗ[ℝ] ch26SymplecticSectionSubmodule w where
  toFun X := ⟨ch26FieldSection (smoothFundamentalField ψ X), fundamentalSymplectic_native ψ w hψ X⟩
  map_add' X Y := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro p
    exact (mfderiv 𝓘(ℝ,D) IE (fun g => ψ.action g p) 1).map_add X Y
  map_smul' r X := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro p
    exact (mfderiv 𝓘(ℝ,D) IE (fun g => ψ.action g p) 1).map_smul r X

omit [FiniteDimensional ℝ D] in
/-- Perfectness forces the entire actual map into the Hamiltonian ideal
once the signed native fundamental bracket identity is available. -/
theorem fundamentalSymplecticLinear_mem_hamiltonian_of_bracket
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w)
    (hH : LieH1Vanishes (D := D) (G := G))
    (hbr : ∀ X Y : D, fundamentalSymplecticLinear ψ w hψ (lieBracketAtUnit (G := G) X Y) =
      -⁅fundamentalSymplecticLinear ψ w hψ X, fundamentalSymplecticLinear ψ w hψ Y⁆)
    (X : D) :
    fundamentalSymplecticLinear ψ w hψ X ∈ ch26HamiltonianSectionIdeal w := by
  let L := fundamentalSymplecticLinear ψ w hψ
  let H := (ch26HamiltonianSectionIdeal w).toSubmodule
  have hle : Submodule.span ℝ (Set.range (fun xy : D × D =>
      lieBracketAtUnit (G := G) xy.1 xy.2)) ≤ H.comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨Y,Z⟩,rfl⟩
    change L (lieBracketAtUnit (G := G) Y Z) ∈ H
    rw [show L (lieBracketAtUnit (G := G) Y Z) = -⁅L Y,L Z⁆ from hbr Y Z]
    exact H.neg_mem (ch26_bracket_mem_HamiltonianSectionIdeal w (L Y) (L Z))
  have hp : Submodule.span ℝ (Set.range (fun xy : D × D =>
      lieBracketAtUnit (G := G) xy.1 xy.2)) = ⊤ := lieH1Vanishes_iff_perfect.mp hH
  rw [hp] at hle
  exact hle (show X ∈ (⊤ : Submodule ℝ D) by simp)

/-- The genuine finite basis lift through the existing Hamiltonian
assignment. The lift lands in actual smooth functions and has the right
Hamiltonian vector field at every point, without a Poisson hypothesis. -/
theorem exists_smoothFundamentalLinearLift
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w)
    (hH : ∀ X, fundamentalSymplecticLinear ψ w hψ X ∈ ch26HamiltonianSectionIdeal w) :
    ∃ τ : D →ₗ[ℝ] A, ∀ X p, hamiltonianVector w (τ X) p = ψ.fundamental X p := by
  classical
  let b := Module.finBasis ℝ D
  let F := fundamentalSymplecticLinear ψ w hψ
  let L := ch26HamiltonianAssignLinear w
  have hb (i) : ∃ f : A, L f = F (b i) := hH (b i)
  let f := fun i => (hb i).choose
  let τ : D →ₗ[ℝ] A := b.constr ℝ f
  have he : L.comp τ = F := by
    apply b.ext
    intro i
    change L (τ (b i)) = F (b i)
    rw [show τ (b i) = f i from b.constr_basis ℝ f i]
    exact (hb i).choose_spec
  refine ⟨τ, fun X p => ?_⟩
  have h := DFunLike.congr_fun he X
  have hh := congrArg (fun s : ch26SymplecticSectionSubmodule w => s.1 p) h
  change (L (τ X)).1 p = ψ.fundamental X p at hh
  rw [ch26HamiltonianAssignLinear_apply] at hh
  exact hh

#print axioms fundamentalSymplecticLinear
#print axioms fundamentalSymplecticLinear_mem_hamiltonian_of_bracket
#print axioms exists_smoothFundamentalLinearLift
end CannasHarness.Smooth.Ch26MomentExistence
