import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.GDelta.Basic

/-! The actual critical values of a smooth map on an open finite
dimensional real chart are null by the stock same-dimension Sard
theorem, and sigma-compact by exhausting the critical set relative
to the open chart. No compactness of the whole chart is required. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Function MeasureTheory MeasureTheory.Measure
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch19PositionOnly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def singularSet (U : Set E) (G : E → E) : Set E :=
  {x ∈ U | (fderiv ℝ G x).det = 0}

def actualRegularValues (U : Set E) (G : E → E) : Set E :=
  (G '' singularSet U G)ᶜ

omit [FiniteDimensional ℝ E] in
theorem mem_actualRegularValues {G : E → E} {U : Set E} {y : E} :
    y ∈ actualRegularValues U G ↔ ∀ x ∈ U, G x = y → (fderiv ℝ G x).det ≠ 0 := by
  constructor
  · intro hy x hx he hz
    exact hy ⟨x,⟨hx,hz⟩,he⟩
  · intro h ⟨x,hx,he⟩
    exact h x hx.1 he hx.2

theorem singularSet_sigmaCompact {G : E → E} {U : Set E} (hU : IsOpen U)
    (hG : ContDiffOn ℝ 1 G U) : IsSigmaCompact (singularSet U G) := by
  let B : Set U := {x | (fderiv ℝ G (x : E)).det = 0}
  have hc : Continuous (fun x : U => fderiv ℝ G (x : E)) :=
    continuousOn_iff_continuous_restrict.mp (hG.continuousOn_fderiv_of_isOpen hU le_rfl)
  have hB : IsClosed B := isClosed_eq (ContinuousLinearMap.continuous_det.comp hc) continuous_const
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  haveI : SigmaCompactSpace B := hB.sigmaCompactSpace
  have hσ : IsSigmaCompact B := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  have he : Subtype.val '' B = singularSet U G := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · intro hx
      exact ⟨⟨x,hx.1⟩,hx.2,rfl⟩
  rw [← he]
  exact IsSigmaCompact.image continuous_subtype_val hσ

theorem actualRegularValues_isGδ {G : E → E} {U : Set E} (hU : IsOpen U)
    (hG : ContDiffOn ℝ 1 G U) : IsGδ (actualRegularValues U G) := by
  have hsub : singularSet U G ⊆ U := fun _ h => h.1
  obtain ⟨K,hK,hEq⟩ :=
    (singularSet_sigmaCompact hU hG).image_of_continuousOn (hG.continuousOn.mono hsub)
  rw [actualRegularValues, ← hEq, compl_iUnion]
  exact IsGδ.iInter_of_isOpen (fun n => (hK n).isClosed.isOpen_compl)

theorem actualRegularValues_full_and_dense [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ]
    {G : E → E} {U : Set E} (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U) :
    (∀ᵐ y ∂μ, y ∈ actualRegularValues U G) ∧ Dense (actualRegularValues U G) := by
  have hnull : μ (G '' singularSet U G) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (f' := fun x => fderiv ℝ G x)
      (fun x hx => by
        have hxd := ((hG x hx.1).contDiffAt (hU.mem_nhds hx.1)).differentiableAt one_ne_zero
        exact hxd.hasFDerivAt.hasFDerivWithinAt)
      (fun _ hx => hx.2)
  have hAE : ∀ᵐ y ∂μ, y ∈ actualRegularValues U G := by
    rw [ae_iff]
    have he : {y | y ∉ actualRegularValues U G} = G '' singularSet U G := by
      ext y
      simp only [actualRegularValues,mem_setOf_eq,mem_compl_iff,not_not]
    rw [he]
    exact hnull
  exact ⟨hAE,dense_of_ae hAE⟩

#print axioms actualRegularValues_isGδ
#print axioms actualRegularValues_full_and_dense

end CannasHarness.Smooth.Ch19PositionOnly
