import CannasHarness.Chapter17ActualKodairaThurstonChartwiseClosedFormSpanning
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000

noncomputable section
open Function Topology
open scoped ContDiff Manifold unitInterval
open CannasHarness.Ch17ActualKodairaThurston

namespace CannasKTActualSpanningRAW

theorem raw_arbitrary_lift_is_closed_and_recovers_original_chart (α : KTNativeOneForm)
    (hs : KTAtlasOneFormSmooth α) (hc : KTAtlasOneFormClosed α) :
    (∀ z u v, fderiv ℝ (ktActualOneFormCoverLift α) z u v =
      fderiv ℝ (ktActualOneFormCoverLift α) z v u) ∧
    ∀ x w, w ∈ (ktComplexChart x).target →
      (ktActualOneFormCoverLift α (ktRealCoordinates w)).comp (fderiv ℝ ktRealCoordinates w) =
        ktActualChartFormCoefficients α x w :=
  ⟨ktActualOneFormCoverLift_closed α hs hc,fun x _ hw => ktActualOneFormCoverLift_recovers_chart α x hw⟩

theorem raw_arbitrary_closed_period_adds_on_literal_path_trans (α : KTNativeOneForm)
    (hs : KTAtlasOneFormSmooth α) (hc : KTAtlasOneFormClosed α)
    (x : Phase) (p r : Path (ktProjection x) (ktProjection x)) :
    (ktActualOneFormLoopCharacter α hs hc x rfl (ktActualLoopClass (p.trans r))).toAdd =
      (ktActualOneFormLoopCharacter α hs hc x rfl (ktActualLoopClass p)).toAdd +
      (ktActualOneFormLoopCharacter α hs hc x rfl (ktActualLoopClass r)).toAdd := by
  let L := ktActualOneFormLoopCharacter α hs hc x rfl
  exact congrArg Multiplicative.toAdd ((congrArg L (ktActualLoopClass_trans p r)).trans
    (L.map_mul (ktActualLoopClass p) (ktActualLoopClass r)))

/-- The new actual radial-mesh character detects a nonzero fifth unit
period on the same original fourth printed generator. -/
theorem raw_radial_period_of_five_dy1_on_actual_gamma4 :
    let c : KTFormWeights := (0,0,5)
    (ktActualOneFormDeckCharacter (ktActualCoordinateForm c)
      (ktActualCoordinateForm_smooth c) (ktActualCoordinateForm_closed c)
      (printedLetter (3 : Fin 4))).toAdd = 5 := by
  intro c
  let α := ktActualCoordinateForm c
  let L := ktRealCoordinateCovector c
  let F := ktClosedCoverRadialPrimitive α
  let γ := printedLetter (3 : Fin 4)
  have hs : KTAtlasOneFormSmooth α := ktActualCoordinateForm_smooth c
  have hc : KTAtlasOneFormClosed α := ktActualCoordinateForm_closed c
  have hB (z : Phase) : ktActualOneFormCoverLift α z = L := by
    have h := ktActualCoverChartForm_pullback c z
    rw [(ktOriginalChartProjection_eventually z).fderiv_eq] at h
    exact (ktActualOneFormCoverLift_local α z z (ktLocalCube_self z)).trans h
  let g : Phase → ℝ := F - L
  have hD (z : Phase) : HasFDerivAt g (0 : Phase →L[ℝ] ℝ) z := by
    have h := ((ktActualOneFormCoverLift_primitive α hs hc).2 z).sub L.hasFDerivAt
    rw [hB z,sub_self] at h
    exact h
  have h := is_const_of_fderiv_eq_zero (fun z => (hD z).differentiableAt)
    (fun z => (hD z).fderiv) (γ • (0 : Phase)) (0 : Phase)
  change F (γ • (0 : Phase)) - L (γ • (0 : Phase)) = F 0 - L 0 at h
  have hy : (γ • (0 : Phase)) (2 : Fin 4) = 1 := by
    change printedGenerator (3 : Fin 4) (0 : Phase) (2 : Fin 4) = 1
    have he := congrFun (printedGenerator_literal (3 : Fin 4) (0 : Phase)) (2 : Fin 4)
    change printedGenerator (3 : Fin 4) (0 : Phase) (2 : Fin 4) = (0 : ℝ) + 1 at he
    simpa only [zero_add] using he
  have hl : L (γ • (0 : Phase)) = 5 := by
    change ktRealCoordinateCovector (0,0,5) (γ • (0 : Phase)) = 5
    rw [ktRealCoordinateCovector_apply]
    norm_num [ktFormPairing,hy]
  change (ktActualOneFormDeckCharacter α hs hc γ).toAdd = 5
  rw [ktActualOneFormDeckCharacter_value_at α hs hc γ (0 : Phase)]
  rw [hl,map_zero] at h
  linarith [h]

theorem raw_same_actual_atlas_spans_with_one_smooth_global_primitive
    (α : KTNativeOneForm) (hs : KTAtlasOneFormSmooth α) (hc : KTAtlasOneFormClosed α) :
    ∃ (c : KTFormWeights) (F : ActualKTQuotient → ℝ),
      ContMDiff KTRealAtlasModel KTRealScalarModel ∞ F ∧
      ∀ (x : Phase) (w : KTComplex), w ∈ (ktComplexChart x).target → ∀ u : KTComplex,
        fderiv ℝ (F ∘ (ktComplexChart x).symm) w u =
          ktActualChartFormCoefficients α x w u -
            ktActualChartFormCoefficients (ktActualCoordinateForm c) x w u := by
  obtain ⟨c,F,hF,h⟩ := ktActualClosedFormChartwise_spanned α hs hc
  refine ⟨c,F,hF,?_⟩
  intro x w hw u
  have he := (h x w hw).2
  rw [ktActualChartFormCoefficients_sub] at he
  exact congrArg (fun D : KTComplex →L[ℝ] ℝ => D u) he

#print axioms raw_arbitrary_lift_is_closed_and_recovers_original_chart
#print axioms raw_arbitrary_closed_period_adds_on_literal_path_trans
#print axioms raw_radial_period_of_five_dy1_on_actual_gamma4
#print axioms raw_same_actual_atlas_spans_with_one_smooth_global_primitive

end CannasKTActualSpanningRAW
