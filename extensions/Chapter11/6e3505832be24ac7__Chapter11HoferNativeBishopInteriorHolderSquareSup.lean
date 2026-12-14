import CannasHarness.Chapter11HoferNativeBishopSameAffineFourthEnergy
import CannasHarness.Chapter11HoferNativeBishopTrueInteriorJetHolder

/-! On the genuine common product ball, an actual jet with a
square-root modulus and a square-integral bound has a quantitative
true uniform bound. The positive mass factors follow from the
existing product-Lebesgue interval formula. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18400000
set_option synthInstance.maxHeartbeats 1090000
noncomputable section
open Set Filter Function Metric Manifold Bundle MeasureTheory Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def nativeBishopCRHolderEnergySup (r L H : ℝ) : ℝ :=
  Real.sqrt (2*H/(2*r)^2+2*(L*Real.sqrt (2*r))^2)

theorem native_bishop_CR_true_local_holder_sup_of_square_integral
    {F : Type*} [NormedAddCommGroup F] (q : P→F) (p : P) (r L H : ℝ)
    (hr : 0<r) (hL : 0≤L) (hH : 0≤H)
    (hq : ContinuousOn q (closedBall p r))
    (hInt : nativeBishopCRLocalSquareIntegral q p r≤H)
    (hMod : ∀ z y : P,z∈closedBall p r→y∈closedBall p r→‖q z-q y‖≤L*Real.sqrt (dist z y)) :
    ∀ z∈closedBall p r,‖q z‖≤nativeBishopCRHolderEnergySup r L H := by
  let μ := Measure.restrict ν (ball p r)
  let D := L*Real.sqrt (2*r)
  let v := (2*r)^2
  have hv : 0<v := by dsimp [v]; positivity
  have hμ : μ.real univ=v := by
    simpa [μ,measureReal_def,v] using native_hofer_CR_shared_ball_volume_square p r hr.le
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (measure_ball_lt_top (μ:=ν) (x:=p) (r:=r)).ne
  have iQ : Integrable (fun y=>‖q y‖^2) μ := native_bishop_CR_local_square_integrable q p r hq
  have iD : Integrable (fun _:P=>2*D^2) μ := integrable_const _
  intro z hz
  have hPt (y : P) (hy : y∈ball p r) : ‖q z‖^2≤2*‖q y‖^2+2*D^2 := by
    have hŷ := ball_subset_closedBall hy
    have hDist : dist z y≤2*r := (dist_triangle_right z y p).trans
      (by simpa only [two_mul] using add_le_add (mem_closedBall.mp hz) (mem_closedBall.mp hŷ))
    have hDZ : ‖q z-q y‖≤D := (hMod z y hz hŷ).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDist) hL)
    have hQ : ‖q z‖≤‖q y‖+D := by
      calc
        ‖q z‖=‖q z-q y+q y‖ := by rw [sub_add_cancel]
        _≤‖q z-q y‖+‖q y‖ := norm_add_le _ _
        _≤‖q y‖+D := (add_le_add hDZ (le_rfl : ‖q y‖≤‖q y‖)).trans_eq (add_comm D ‖q y‖)
    exact (pow_le_pow_left₀ (norm_nonneg _) hQ 2).trans (by nlinarith [sq_nonneg (‖q y‖-D)])
  have hM : (∫ _ : P,‖q z‖^2 ∂μ)≤∫ y,2*‖q y‖^2+2*D^2 ∂μ := by
    apply integral_mono_ae (integrable_const _) ((iQ.const_mul 2).add iD)
    filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_ball (x:=p) (ε:=r))] with y hy
    exact hPt y hy
  rw [integral_add (iQ.const_mul 2) iD,integral_const_mul,integral_const,integral_const,
    smul_eq_mul,smul_eq_mul,hμ] at hM
  have hCap : 2*(∫ y,‖q y‖^2 ∂μ)≤2*H := mul_le_mul_of_nonneg_left hInt (by norm_num)
  have hb : v*‖q z‖^2≤2*H+v*(2*D^2) := hM.trans (add_le_add hCap le_rfl)
  have hDiv : ‖q z‖^2≤(2*H+v*(2*D^2))/v := (le_div_iff₀ hv).mpr (by rw [mul_comm (‖q z‖^2) v]; exact hb)
  have hBd : ‖q z‖^2≤2*H/v+2*D^2 := hDiv.trans_eq (by field_simp [hv.ne'])
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hBd

#print axioms native_bishop_CR_true_local_holder_sup_of_square_integral
end CannasHarness.Smooth.Ch11HoferNativeBubble
