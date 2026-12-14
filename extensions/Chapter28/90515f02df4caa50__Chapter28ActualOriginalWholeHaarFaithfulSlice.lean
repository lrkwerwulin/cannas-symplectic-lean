import CannasHarness.Chapter28ActualOriginalWholeHaarLagrangianDual
import CannasHarness.Chapter28ActualClosedStabilizerFaithfulSlice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalWholeHaarFaithfulSlice
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualUnmarkedFullStabilizerDerivative
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOrbitSymplecticSubspace
open CannasHarness.Chapter28ActualOriginalFullStabilizerHaarSymplecticSlice
open CannasHarness.Chapter28ActualOriginalFullHaarOrbitRightInverse
open CannasHarness.Chapter28ActualOriginalWholeHaarLagrangianDual
open CannasHarness.Chapter28ActualClosedStabilizerFaithfulSlice

variable {N E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local notation "Iₘ" => 𝓘(ℝ,E)
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance originalLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

/-- On the very same Haar slice, the kernel of the restricted native
action equals the identity-jet kernel of the whole original action.
This equality is pointwise, before imposing effectivity or
connectedness of the original manifold. -/
theorem actualOriginalWholeHaarSliceRep_eq_one_iff_identity_jet
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (hω : ψ.IsSymplectic Ω)
    (h : ψ.stabilizer p) :
    actualOriginalFullHaarSliceRep ψ p Ω S h = 1 ↔
      (mfderiv Iₘ Iₘ (ψ.action h.val) p : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
  let Z := actualOriginalFullHaarSliceOrthogonal ψ p Ω S
  let J := actualUnmarkedFullStabilizerDerivative ψ p
  let Q := actualOriginalFullHaarSliceRep ψ p Ω S
  obtain ⟨_,-,-,-,-,-,-,-,-,-,-,hZF,-⟩ := exists_actualOriginalWholeHaarLagrangianDual ψ p Ω S hω
  have hWZ : IsCompl S.W Z :=
    actualSymplecticSummand_isCompl_ortho (actualNativeOrbitBilinear Ω.form p)
      (actualNativeOrbitBilinear_alt Ω.form p).isRefl S.W S.slice_form_nondegenerate
  change Q h = 1 ↔ _
  constructor
  · intro hQ
    apply ContinuousLinearMap.ext
    intro x
    have hx : x ∈ S.W ⊔ Z := hWZ.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨w,hw,z,hz,he⟩ := Submodule.mem_sup.mp hx
    have hwJ : J h w = w := by
      change mfderiv Iₘ Iₘ (ψ.action h.val) p (⟨w,hw⟩ : S.W).val = _
      rw [← actualOriginalFullHaarSliceRep_apply ψ p Ω S h]
      change (Q h (⟨w,hw⟩ : S.W)).val = w
      rw [hQ]
      rfl
    have hzJ : J h z = z := hZF h ⟨z,hz⟩
    change J h x = x
    rw [← he,map_add,hwJ,hzJ]
  · intro hJ
    apply ContinuousLinearEquiv.ext
    funext w
    apply Subtype.ext
    change (actualOriginalFullHaarSliceRep ψ p Ω S h w).val = w.val
    rw [actualOriginalFullHaarSliceRep_apply ψ p Ω S h w,hJ]
    rfl

variable [PreconnectedSpace M]

/-- An effective action on the original preconnected manifold has a
faithful real symplectic representation of its full stabilizer on
this exact slice. The stabilizer itself need not be assumed connected. -/
theorem actualOriginalWholeHaarSliceRep_faithful
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (hω : ψ.IsSymplectic Ω)
    (hEff : ∀ g : G, (∀ q : M, ψ.action g q = q) → g = 1) :
    Injective (actualOriginalFullHaarSliceRep ψ p Ω S) :=
  actualOriginalNativeSliceRep_faithful_of_kernel ψ p S.W
    (actualOriginalFullHaarSliceRep ψ p Ω S)
    (fun h ↦ (actualOriginalWholeHaarSliceRep_eq_one_iff_identity_jet ψ p Ω S hω h).mp) hEff

/-- Entry from the original Hamiltonian data. The constructed W has its
own actual restricted form and operator-continuous derivative action.
Neither a marked torus isomorphism nor a candidate W is an input. -/
theorem exists_actualOriginalWholeHaarFaithfulSlice
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω)
    (hEff : ∀ g : G, (∀ q : M, ψ.action g q = q) → g = 1) :
    ∃ S : ActualOriginalFullHaarSymplecticSlice ψ p Ω,
      let Q := actualOriginalFullHaarSliceRep ψ p Ω S
      Continuous (fun h : ψ.stabilizer p ↦ (Q h).toContinuousLinearMap) ∧
      Injective Q ∧
      ∀ (h : ψ.stabilizer p) (u v : S.W),
        ((actualNativeOrbitBilinear Ω.form p).restrict S.W) (Q h u) (Q h v) =
        ((actualNativeOrbitBilinear Ω.form p).restrict S.W) u v := by
  obtain ⟨S⟩ := exists_actualOriginalFullHaarSymplecticSlice ψ p Ω μ hμ hω
  exact ⟨S,actualOriginalFullHaarSliceRep_continuous ψ p Ω S,
    actualOriginalWholeHaarSliceRep_faithful ψ p Ω S hω hEff,
    actualOriginalFullHaarSliceRep_preserves ψ p Ω S hω⟩

#print axioms actualOriginalWholeHaarSliceRep_eq_one_iff_identity_jet
#print axioms actualOriginalWholeHaarSliceRep_faithful
#print axioms exists_actualOriginalWholeHaarFaithfulSlice
end CannasHarness.Chapter28ActualOriginalWholeHaarFaithfulSlice
