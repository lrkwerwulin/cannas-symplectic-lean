import CannasHarness.Chapter24ActualSO3KksChartClosed

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators

namespace CannasHarness.Chapter24ActualSO3KksChartClosedRaw
open Chapter22ActualSO3CotangentLift Chapter24ActualSO3CoadjointNormalPlane
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3CoadjointRotatedAtlas
  Chapter24ActualSO3SmoothKks Chapter24ActualSO3KksChartClosed

theorem literal_so3_kks_exterior_signed_sum_is_zero_raw {x : Position} {hx : x ≠ 0}
    (A : NativeSO3CoadjointSpherePatch x hx) (g : G) (u : OrthogonalPlane x)
    (w : Fin 3 → OrthogonalPlane x) :
    (∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) •
      fderiv ℝ (actualOrbitChartKksPullback A g) u (w i) (Fin.removeNth i w)) = 0 := by
  have h := congrArg (fun form : OrthogonalPlane x [⋀^Fin 3]→L[ℝ] ℝ => form w)
    (actualOrbitKks_chart_exterior_derivative_zero A g u)
  simpa only [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousAlternatingMap.coe_zero,Pi.zero_apply] using h

#print axioms literal_so3_kks_exterior_signed_sum_is_zero_raw
end CannasHarness.Chapter24ActualSO3KksChartClosedRaw
