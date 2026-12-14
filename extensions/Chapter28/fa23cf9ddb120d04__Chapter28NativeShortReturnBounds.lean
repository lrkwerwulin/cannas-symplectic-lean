import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set
open scoped Topology
namespace CannasHarness.Chapter28NativeShortReturnBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A half-identity operator error over a literal positive time
segment gives a quantitative displacement bound for the actual
curve. The vector v is the initial speed in the application. -/
theorem shortCurve_displacement_linear_error (g : ℝ → E) (v : E) (D : ℝ → E →L[ℝ] E)
    {h : ℝ} (hh : 0 ≤ h)
    (hDer : ∀ s ∈ Icc 0 h, HasDerivAt g (D s v) s)
    (hOp : ∀ s ∈ Icc 0 h, ‖D s - ContinuousLinearMap.id ℝ E‖ ≤ (1/2:ℝ)) :
    ‖g h - g 0 - h • v‖ ≤ (1/2:ℝ) * ‖v‖ * h := by
  let L := ContinuousLinearMap.id ℝ E
  let u : ℝ → E := fun s ↦ g s - s • v
  have hu (s : ℝ) (hs : s ∈ Icc 0 h) : HasDerivAt u ((D s - L) v) s := by
    have hL := (hDer s hs).sub ((hasDerivAt_id' (x:=s)).smul_const v)
    change HasDerivAt (g - fun r : ℝ ↦ r • v) ((D s - L) v) s
    simpa only [sub_apply,ContinuousLinearMap.id_apply,L,one_smul] using hL
  have hn (s : ℝ) (hs : s ∈ Ico 0 h) : ‖(D s-L) v‖ ≤ (1/2:ℝ)*‖v‖ :=
    ((D s-L).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hOp s (Ico_subset_Icc_self hs)) (norm_nonneg _))
  have hM := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs ↦ (hu s hs).hasDerivWithinAt) hn h (right_mem_Icc.mpr hh)
  simpa only [u,zero_smul,sub_zero,sub_right_comm] using hM

/-- The same operator bound rules out positive short returns with
nonzero initial speed, without ever dividing by the speed. -/
theorem shortCurve_initial_speed_eq_zero_of_return (g : ℝ → E) (v : E) (D : ℝ → E →L[ℝ] E)
    {h : ℝ} (hh : 0 < h)
    (hDer : ∀ s ∈ Icc 0 h, HasDerivAt g (D s v) s)
    (hOp : ∀ s ∈ Icc 0 h, ‖D s - ContinuousLinearMap.id ℝ E‖ ≤ (1/2:ℝ))
    (hReturn : g h = g 0) : v = 0 := by
  have hM := shortCurve_displacement_linear_error g v D hh.le hDer hOp
  rw [hReturn,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hh] at hM
  have hb : h * ‖v‖ ≤ h * ((1/2:ℝ)*‖v‖) := hM.trans_eq (mul_comm _ _)
  have hc : ‖v‖ ≤ (1/2:ℝ)*‖v‖ := le_of_mul_le_mul_left hb hh
  exact norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _))

/-- If the initial speed is zero in the same differential identity,
all coordinates stay constant along the entire true segment. -/
theorem shortCurve_constant_on_zero_speed (g : ℝ → E) (D : ℝ → E →L[ℝ] E)
    {h : ℝ} (hDer : ∀ s ∈ Icc 0 h, HasDerivAt g (D s 0) s) :
    ∀ s ∈ Icc 0 h, g s = g 0 := by
  intro s hs
  have hz (t : ℝ) (ht : t ∈ Icc 0 h) : HasDerivWithinAt g (0:E) (Icc 0 h) t := by
    simpa only [map_zero] using (hDer t ht).hasDerivWithinAt
  have hM := norm_image_sub_le_of_norm_deriv_le_segment' hz
    (fun _ _ ↦ (show ‖(0:E)‖ ≤ (0:ℝ) by rw [norm_zero])) s hs
  have he : ‖g s - g 0‖ = 0 := le_antisymm (by simpa only [zero_mul] using hM) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp he)

#print axioms shortCurve_displacement_linear_error
#print axioms shortCurve_initial_speed_eq_zero_of_return
#print axioms shortCurve_constant_on_zero_speed
end CannasHarness.Chapter28NativeShortReturnBounds
