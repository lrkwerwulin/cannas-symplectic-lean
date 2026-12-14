import CannasHarness.Chapter17ActualKodairaThurstonQuotientTwoForm
import CannasHarness.Chapter17ActualKodairaThurstonClosedFormCoverLift
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-! The true native manifold derivative of the original covering
projection pulls the verified quotient symplectic form back to the
literal form on the original R⁴ cover. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section
open Set Filter Function Topology
open scoped ContDiff Manifold

namespace CannasHarness.Ch17ActualKodairaThurston

theorem ktInverseDerivative_comp_actualCoordinate (z : Phase) :
    (fderiv ℝ ktRealCoordinates (ktComplexCoordinates z)).comp (fderiv ℝ ktComplexCoordinates z) =
      ContinuousLinearMap.id ℝ Phase := by
  have hκ := ((ktComplexCoordinates_realContDiff ω).differentiable (by decide) z).hasFDerivAt
  have hρ := ((ktRealCoordinates_realContDiff ω).differentiable (by decide)
    (ktComplexCoordinates z)).hasFDerivAt
  have hd := hρ.comp z hκ
  have he : ktRealCoordinates ∘ ktComplexCoordinates = id := funext ktComplexCoordinates_leftInverse
  rw [he] at hd
  exact hd.unique (hasFDerivAt_id z)

theorem ktActualProjection_mfderiv_eq_preferred_chart_derivative (z : Phase) :
    mfderiv KTRealPhaseModel KTRealAtlasModel ktProjection z =
      fderiv ℝ (chartAt KTComplex (ktProjection z) ∘ ktProjection) z := by
  have hω : (ω : ℕ∞ω) ≠ 0 := by decide
  have hmd := ktActualProjection_contMDiff.mdifferentiableAt (x := z) hω
  rw [hmd.mfderiv]
  have hEq : writtenInExtChartAt KTRealPhaseModel KTRealAtlasModel z ktProjection =
      chartAt KTComplex (ktProjection z) ∘ ktProjection := by
    unfold writtenInExtChartAt
    rw [extChartAt_model_space_eq_id]
    rfl
  have hr : range KTRealPhaseModel = univ := by
    change range (@id Phase) = univ
    exact range_id
  have hz : (extChartAt KTRealPhaseModel z) z = z := rfl
  rw [hEq,hr,hz,fderivWithin_univ]

theorem ktActualQuotientCanonicalTwoForm_native_projection_pullback (z : Phase) :
    (ktActualQuotientCanonicalTwoForm (ktProjection z)).compContinuousLinearMap
      (mfderiv KTRealPhaseModel KTRealAtlasModel ktProjection z) = printedTwoForm := by
  let w := ktComplexCoordinates z
  let C := chartAt KTComplex (ktProjection z)
  let T := fderiv ℝ (C ∘ (ktComplexChart z).symm) w
  let K := fderiv ℝ ktComplexCoordinates z
  let J := fderiv ℝ ktRealCoordinates w
  have hw : w ∈ (ktComplexChart z).target :=
    ktComplexCoordinate_mem_chartTarget (ktLocalCube_self z)
  have hT : ktCanonicalTwoFormInChart.compContinuousLinearMap T =
      ktCanonicalTwoFormInChart := by
    have h := ktActualQuotientCanonicalTwoForm_chart_coefficients z hw
    unfold ktActualChartTwoFormCoefficients at h
    rw [ktRealChart_of_cover_projection] at h
    exact h
  have hP := (ktRealPreferredChartProjection_hasFDerivAt z z (ktLocalCube_self z)).fderiv
  have hi : J.comp K = ContinuousLinearMap.id ℝ Phase :=
    ktInverseDerivative_comp_actualCoordinate z
  have hJ : printedTwoForm.compContinuousLinearMap J = ktCanonicalTwoFormInChart :=
    ktCanonicalTwoForm_pullback_inverse_chart w
  rw [ktActualProjection_mfderiv_eq_preferred_chart_derivative,hP]
  change ktCanonicalTwoFormInChart.compContinuousLinearMap (T.comp K) = _
  calc
    _ = (ktCanonicalTwoFormInChart.compContinuousLinearMap T).compContinuousLinearMap K := rfl
    _ = ktCanonicalTwoFormInChart.compContinuousLinearMap K :=
      congrArg (fun b => b.compContinuousLinearMap K) hT
    _ = (printedTwoForm.compContinuousLinearMap J).compContinuousLinearMap K :=
      congrArg (fun b => b.compContinuousLinearMap K) hJ.symm
    _ = printedTwoForm.compContinuousLinearMap (J.comp K) := rfl
    _ = _ := by
      rw [hi]
      apply ContinuousAlternatingMap.ext
      intro a
      rfl

/-- The original compact manifold carries the descended closed
nondegenerate form, with the exact printed projection normalization.
This does not make a Kähler or cohomology comparison claim. -/
theorem ktActualQuotient_original_symplectic_form :
    KTAtlasTwoFormSmooth ktActualQuotientCanonicalTwoForm ∧
      KTAtlasTwoFormClosed ktActualQuotientCanonicalTwoForm ∧
      KTTwoFormNondegenerate ktActualQuotientCanonicalTwoForm ∧
      ∀ z : Phase, (ktActualQuotientCanonicalTwoForm (ktProjection z)).compContinuousLinearMap
        (mfderiv KTRealPhaseModel KTRealAtlasModel ktProjection z) = printedTwoForm :=
  ⟨ktActualQuotientCanonicalTwoForm_smooth,ktActualQuotientCanonicalTwoForm_closed,
    ktActualQuotientCanonicalTwoForm_nondegenerate,
    ktActualQuotientCanonicalTwoForm_native_projection_pullback⟩

#print axioms ktInverseDerivative_comp_actualCoordinate
#print axioms ktActualProjection_mfderiv_eq_preferred_chart_derivative
#print axioms ktActualQuotientCanonicalTwoForm_native_projection_pullback
#print axioms ktActualQuotient_original_symplectic_form

end CannasHarness.Ch17ActualKodairaThurston
