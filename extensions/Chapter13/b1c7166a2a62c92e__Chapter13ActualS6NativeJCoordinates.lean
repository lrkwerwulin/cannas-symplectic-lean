import CannasHarness.Chapter13ActualS6NativeJPointwise

/-!
# Smooth chart coefficient of the same native J

Both derivatives in the ambient formula are actual derivatives of the specific
opposite stereographic functions. The formula is deduced from the true inclusion
chain and actual inverse chart identities, not imposed as a chart-coherence premise.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

noncomputable section
open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter13ActualSixSphere

local instance : ChartedSpace ActualS6Model ActualS6 := actualS6StereoChartedSpace

local notation "IS6" => 𝓘(ℝ,ActualS6Model)
local notation "IE7" => 𝓘(ℝ,E7)

local instance : IsManifold IS6 ∞ ActualS6 := actual_s6_stereo_isManifold

/-- Actual derivative of the forward map, actual cross product at the same
ambient point, and actual derivative of the inverse map. -/
def actualS6NativeJChartCoeff (s : ℝ) (v : ActualS6Model) :
    ActualS6Model →L[ℝ] ActualS6Model :=
  (fderiv ℝ (actualS6StereoForwardAmbient s) (actualS6StereoBackAmbient s v)).comp
    ((actualCrossSevenLeft (actualS6StereoBackAmbient s v)).comp
      (fderiv ℝ (actualS6StereoBackAmbient s) v))

/-- The chart coefficient is jointly smooth on the entire genuine chart target. -/
theorem actual_s6_native_J_chart_coeff_smooth (s : ℝ) (hs : s^2=1) :
    ContDiff ℝ ∞ (actualS6NativeJChartCoeff s) := by
  let U : Set E7 := {x | actualS6StereoDen s x ≠ 0}
  have ho : IsOpen U :=
    isOpen_ne_fun (actual_s6_stereo_den_smooth s).continuous continuous_const
  have h_maps : MapsTo (actualS6StereoBackAmbient s) Set.univ U := by
    intro v _
    change actualS6StereoDen s (actualS6StereoBackAmbient s v) ≠ 0
    rw [actual_s6_stereo_same_den_on_back s hs]
    exact div_ne_zero (by norm_num) (actual_s6_stereo_back_den_pos v).ne'
  have hF : ContDiffOn ℝ ∞ (fderiv ℝ (actualS6StereoForwardAmbient s)) U :=
    (actual_s6_stereo_forward_smooth s).fderiv_of_isOpen ho (by simp)
  have hF' : ContDiff ℝ ∞
      (fun v : ActualS6Model => fderiv ℝ (actualS6StereoForwardAmbient s)
        (actualS6StereoBackAmbient s v)) :=
    contDiffOn_univ.mp (hF.comp (actual_s6_stereo_back_smooth s).contDiffOn h_maps)
  have hB : ContDiff ℝ ∞ (fderiv ℝ (actualS6StereoBackAmbient s)) :=
    (actual_s6_stereo_back_smooth s).fderiv_right (by simp)
  have hCross : ContDiff ℝ ∞
      (fun v : ActualS6Model => actualCrossSevenLeft (actualS6StereoBackAmbient s v)) :=
    actual_cross_seven_operator_smooth.comp (actual_s6_stereo_back_smooth s)
  exact hF'.clm_comp (hCross.clm_comp hB)

/-- Literal chart conjugation of the already constructed global intrinsic J.
This uses the actual manifold derivatives of both chart directions. -/
theorem actual_s6_native_J_true_chart_eq (s : ℝ) (hs : s^2=1)
    (x : ActualS6) (hx : x ∈ (actualS6Stereo s hs).source) :
    (mfderiv IS6 IS6 (actualS6Stereo s hs : ActualS6 → ActualS6Model) x).comp
      ((actualS6NativeJ x).comp (mfderiv IS6 IS6
        ((actualS6Stereo s hs).symm : ActualS6Model → ActualS6) ((actualS6Stereo s hs) x))) =
      actualS6NativeJChartCoeff s ((actualS6Stereo s hs) x) := by
  let e := actualS6Stereo s hs
  let y := e x
  let P := (actual_s6_stereo_mdifferentiable s hs).mfderiv hx
  let A := actualS6InclusionDerivative x
  let B := fderiv ℝ (actualS6StereoBackAmbient s) y
  let R := fderiv ℝ (actualS6StereoForwardAmbient s) (actualS6StereoBackAmbient s y)
  have hback : actualS6StereoBack s hs y = x := e.left_inv hx
  have hamb : actualS6StereoBackAmbient s y = (x : E7) :=
    congrArg (fun p : ActualS6 => (p : E7)) hback
  have hB : B = A.comp P.symm.toContinuousLinearMap := by
    have h := actual_s6_native_incl_mfderiv_in_inverse_chart s hs y
    rw [hback] at h
    exact h
  have hR : R.comp B = ContinuousLinearMap.id ℝ ActualS6Model :=
    actual_s6_stereo_back_deriv_left_inverse s hs y
  have hP (u : ActualNativeS6Tangent x) : P u = R (A u) := by
    have h := congrArg (fun L : ActualS6Model →L[ℝ] ActualS6Model => L (P u)) hR
    change R (B (P u)) = P u at h
    rw [hB] at h
    change R (A (P.symm (P u))) = P u at h
    rw [P.symm_apply_apply] at h
    exact h.symm
  apply ContinuousLinearMap.ext
  intro w
  change P (actualS6NativeJ x (P.symm w)) =
      R (actualCrossSeven (actualS6StereoBackAmbient s y) (B w))
  rw [hP, actual_s6_native_J_intertwines, hamb, hB]
  rfl

#print axioms actualS6NativeJChartCoeff
#print axioms actual_s6_native_J_chart_coeff_smooth
#print axioms actual_s6_native_J_true_chart_eq
end CannasHarness.Chapter13ActualSixSphere
