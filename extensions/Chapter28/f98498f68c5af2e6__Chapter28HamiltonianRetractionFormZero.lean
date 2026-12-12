import CannasHarness.Chapter28ActualOrbitRetractionDifferential

/-! The zero-orbit term of the actual relative form homotopy: native
Hamiltonian invariance implies ALL-g orbit isotropy, and the ORIGINAL
symplectic two-form pulls back to zero by the genuinely constructed
original-orbit retraction. No relative primitive/minimal coupling yet. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28HamiltonianRetractionFormZero
open CannasHarness.Smooth
open CannasHarness.NativeStabilizerTangent
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Smooth.Ch27RegularMomentKernel
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28UniformAssociatedOrbitTube
open CannasHarness.Chapter28ActualOrbitRetractionDifferential
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,D)

/-- All original orbit differentials are isotropic from the actual
Hamiltonian identities at p plus native derivative preservation along
that orbit. Reuses, rather than reclaims, the accepted unit isotropy. -/
theorem actual_orbit_pairing_zero_from_momentum (ψ : SmoothAction D G E M) (p : M)
    (omega : M → LinearMap.BilinForm ℝ E)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv I I (ψ.action g) p u) (mfderiv I I (ψ.action g) p v) = omega p u v)
    (Hμ : D → M → ℝ) (hdμ : ∀ a, MDifferentiableAt I 𝓘(ℝ,ℝ) (Hμ a) p)
    (hinv : ∀ a (g : G), Hμ a (ψ.action g p) = Hμ a p)
    (hHam : ∀ (a : D) (v : E), omega p (mfderiv J I (fun g : G ↦ ψ.action g p) 1 a) v =
      mfderiv I 𝓘(ℝ,ℝ) (Hμ a) p v) (g : G) (a b : D) :
    omega (ψ.action g p) (mfderiv J I (fun k : G ↦ ψ.action k p) g a)
      (mfderiv J I (fun k : G ↦ ψ.action k p) g b) = 0 := by
  letI : MulAction G M := ψ.toMulAction
  have ho : MDifferentiableAt J I (fun g : G ↦ ψ.action g p) 1 :=
    (ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have hUnit (u v : D) : omega p (mfderiv J I (fun k : G ↦ ψ.action k p) 1 u)
      (mfderiv J I (fun k : G ↦ ψ.action k p) 1 v) = 0 :=
    orbitTangent_isotropic_of_invariant_momentum I p J (omega p) Hμ ho hdμ hinv hHam _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
  obtain ⟨A,B,_,hB,hEq⟩ := nativeOrbitDifferential_translation ψ p g
  have ha := hEq (A.symm a)
  have hb := hEq (A.symm b)
  rw [A.apply_symm_apply] at ha hb
  have hBg (v : E) : B v = mfderiv I I (ψ.action g) p v :=
    congrArg (fun K : E →L[ℝ] E ↦ K v) hB
  rw [ha,hb,hBg,hBg,homega]
  exact hUnit (A.symm a) (A.symm b)

/-- For the ACTUAL retraction, the original omega pullback is zero;
no orbit-isotropy conclusion or primitive is assumed as input. -/
theorem actual_retraction_pairing_zero_from_momentum
    {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
    {C : ActualStabilizerTransverseChart ψ p L N}
    (T : ActualTopologicalAssociatedTube ψ p C) (R : UniformOrbitProduct T)
    (omega : M → LinearMap.BilinForm ℝ E)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv I I (ψ.action g) p u) (mfderiv I I (ψ.action g) p v) = omega p u v)
    (Hμ : D → M → ℝ) (hdμ : ∀ a, MDifferentiableAt I 𝓘(ℝ,ℝ) (Hμ a) p)
    (hinv : ∀ a (g : G), Hμ a (ψ.action g p) = Hμ a p)
    (hHam : ∀ (a : D) (v : E), omega p (mfderiv J I (fun g : G ↦ ψ.action g p) 1 a) v =
      mfderiv I 𝓘(ℝ,ℝ) (Hμ a) p v) (q : TubeQuotient T) (u v : E) :
    letI := tubeChartedSpace T
    omega (actualOriginalRetraction T q)
      (mfderiv I I (actualOriginalRetraction T) q u)
      (mfderiv I I (actualOriginalRetraction T) q v) = 0 :=
  actualOriginalRetraction_pullback_pairing_zero T R omega
    (actual_orbit_pairing_zero_from_momentum ψ p omega homega Hμ hdμ hinv hHam) q u v

section ActualSymplecticForm
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Actual native ORIGINAL symplectic two-form, with its exact tensor
pullback definition, has zero retraction pullback. This is the genuine
zero-orbit term needed in the relative de Rham homotopy formula. -/
theorem actual_symplectic_retraction_pullback_zero
    {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
    {C : ActualStabilizerTransverseChart ψ p L N}
    (T : ActualTopologicalAssociatedTube ψ p C) (R : UniformOrbitProduct T)
    (eta : SymplecticForm E M)
    (homega : ∀ (g : G) (u v : E), Form.eval₂ eta.form (ψ.action g p)
      (mfderiv I I (ψ.action g) p u) (mfderiv I I (ψ.action g) p v) = Form.eval₂ eta.form p u v)
    (Hμ : D → M → ℝ) (hdμ : ∀ a, MDifferentiableAt I 𝓘(ℝ,ℝ) (Hμ a) p)
    (hinv : ∀ a (g : G), Hμ a (ψ.action g p) = Hμ a p)
    (hHam : ∀ (a : D) (v : E), Form.eval₂ eta.form p (mfderiv J I (fun g : G ↦ ψ.action g p) 1 a) v =
      mfderiv I 𝓘(ℝ,ℝ) (Hμ a) p v) :
    letI := tubeChartedSpace T
    Form.pullback (E := E) (actualOriginalRetraction T) eta.form = 0 := by
  letI := tubeChartedSpace T
  let omega := nativeBilin eta
  have hO : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv I I (ψ.action g) p u) (mfderiv I I (ψ.action g) p v) = omega p u v := by
    intro g u v
    simpa only [omega,nativeBilin_apply] using homega g u v
  have hH : ∀ (a : D) (v : E), omega p (mfderiv J I (fun g : G ↦ ψ.action g p) 1 a) v =
      mfderiv I 𝓘(ℝ,ℝ) (Hμ a) p v := by
    intro a v
    simpa only [omega,nativeBilin_apply] using hHam a v
  have hZero (q : TubeQuotient T) (u v : E) :
      eta.form (actualOriginalRetraction T q)
        ![mfderiv I I (actualOriginalRetraction T) q u,mfderiv I I (actualOriginalRetraction T) q v] = 0 := by
    simpa only [omega,nativeBilin_apply,Form.eval₂] using
      actual_retraction_pairing_zero_from_momentum T R omega hO Hμ hdμ hinv hH q u v
  funext q
  apply ContinuousAlternatingMap.ext
  intro a
  have ha : a = ![a 0,a 1] := by
    funext i
    fin_cases i <;> rfl
  rw [ha]
  simp only [Form.pullback,ContinuousAlternatingMap.compContinuousLinearMap_apply,Pi.zero_apply]
  have hv : (mfderiv I I (actualOriginalRetraction T) q) ∘ ![a 0,a 1] =
      ![mfderiv I I (actualOriginalRetraction T) q (a 0),mfderiv I I (actualOriginalRetraction T) q (a 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  exact hZero q (a 0) (a 1)
end ActualSymplecticForm
end CannasHarness.Chapter28HamiltonianRetractionFormZero
