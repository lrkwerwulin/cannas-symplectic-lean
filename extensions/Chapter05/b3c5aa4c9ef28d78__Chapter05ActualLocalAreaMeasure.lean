import CannasHarness.Chapter05AllValidChartReturn
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.MeasureTheory.Group.Measure
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000
noncomputable section
open Set Filter Topology MeasureTheory Module
open scoped ContDiff ENNReal
namespace CannasHarness.Smooth.Ch05ActualLocalAreaMeasure
open Ch05AllValidChartReturn Ch05GeneratedAreaCalculus Ch05ActualChordGenerating
open Ch05ActualBilliardArea Ch05NativeArclengthCharts Ch05OriginalChiAnnulus Ch05OriginalChiCircle

/-- The NATIVE determinant on R×R is the actual standard coordinate
area pairing of the images of the two standard basis vectors. -/
theorem plane_native_det (D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    D.det = planeArea (D (1, 0)) (D (0, 1)) := by
  change LinearMap.det (D : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = _
  rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Basis.coe_finTwoProd_repr, planeArea]

/-- Actual chart return has native determinant ONE throughout its
REAL open partial-homeomorphism source. No determinant premise is supplied. -/
theorem actual_partial_return_det_one
    (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (ci co : ℝ) (x : ℝ × ℝ)
    (hx : x ∈ (actualPartialReturn K hK hs χ hχ hb hu hp hId ci co).source) :
    (fderiv ℝ (actualPartialReturn K hK hs χ hχ hb hu hp hId ci co) x).det = 1 := by
  have hh := (actualPartialReturn_source_iff K hK hs χ hχ hb hu hp hId ci co x).mp hx
  have hsm := actual_return_smooth_any_valid_charts K hK hs χ hχ hb hu hp hId ci co x hh.1 hh.2
  have ha := actual_local_return_area_from_smooth_chart K hK hs χ hχ hb hu hp hId ci co x hh.1 hh.2 hsm (1, 0) (0, 1)
  have he : (actualPartialReturn K hK hs χ hχ hb hu hp hId ci co : (ℝ × ℝ) → (ℝ × ℝ)) =
      actualLocalReturn K hK hs χ hχ hb hu hp hId ci co := funext (actualPartialReturn_apply K hK hs χ hχ hb hu hp hId ci co)
  rw [he, plane_native_det]
  simpa [planeArea] using ha

/-- GENUINE Lebesgue image-measure equality for every measurable subset
of a REAL valid native chart-return domain. This bridges the proved area
covector statement to actual measure theory using native Jacobian.
No smoothness, injectivity, or Jacobian=1 premise is input. -/
theorem actual_chart_return_volume_image
    (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (ci co : ℝ) (s : Set (ℝ × ℝ))
    (hsmeas : MeasurableSet s)
    (hsub : s ⊆ (actualPartialReturn K hK hs χ hχ hb hu hp hId ci co).source) :
    volume ((actualPartialReturn K hK hs χ hχ hb hu hp hId ci co) '' s) = volume s := by
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  let e := actualPartialReturn K hK hs χ hχ hb hu hp hId ci co
  have he : (e : (ℝ × ℝ) → (ℝ × ℝ)) = actualLocalReturn K hK hs χ hχ hb hu hp hId ci co :=
    funext (actualPartialReturn_apply K hK hs χ hχ hb hu hp hId ci co)
  have hder : ∀ x ∈ s, HasFDerivWithinAt e (fderiv ℝ e x) s x := by
    intro x hx
    have hh := (actualPartialReturn_source_iff K hK hs χ hχ hb hu hp hId ci co x).mp (hsub hx)
    have hsm := actual_return_smooth_any_valid_charts K hK hs χ hχ hb hu hp hId ci co x hh.1 hh.2
    rw [he]
    exact (hsm.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hj := lintegral_abs_det_fderiv_eq_addHaar_image (volume : Measure (ℝ × ℝ)) hsmeas hder (e.injOn.mono hsub)
  calc
    volume (e '' s) = ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ e x).det| := hj.symm
    _ = ∫⁻ _x in s, (1 : ℝ≥0∞) := by
      apply setLIntegral_congr_fun hsmeas
      intro x hx
      change ENNReal.ofReal |(fderiv ℝ (actualPartialReturn K hK hs χ hχ hb hu hp hId ci co) x).det| = 1
      rw [actual_partial_return_det_one K hK hs χ hχ hb hu hp hId ci co x (hsub hx)]
      norm_num
    _ = volume s := by simp

#print axioms plane_native_det
#print axioms actual_partial_return_det_one
#print axioms actual_chart_return_volume_image
end CannasHarness.Smooth.Ch05ActualLocalAreaMeasure
