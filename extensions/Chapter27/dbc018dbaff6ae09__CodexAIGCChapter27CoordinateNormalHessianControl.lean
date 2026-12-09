import CannasHarness.CodexAIGCChapter27CoordinateNormalHessian
import CannasHarness.CodexAIGCChapter27SmoothHessianLipschitz
import Mathlib.Analysis.Normed.Operator.NormedSpace

set_option autoImplicit false
set_option maxSynthPendingDepth 4
open Set Filter
open scoped Topology ContDiff
namespace CannasHarness.Smooth.Ch27CoordinateNormalHessianControl
open Ch27SymmetricDualForms Ch27CoordinateNormalDerivatives Ch27CoordinateNormalHessian
open Ch27SmoothHessianLipschitz

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem normalHessian_norm_sub_le {f : E × V → ℝ} {x y : E × V}
    (hx : ContDiffAt ℝ 2 f x) (hy : ContDiffAt ℝ 2 f y) :
    ‖normalHessian f x - normalHessian f y‖ ≤
      ‖restrictNormal (E := E) (V := V)‖ *
        ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ := by
  change ‖(normalHessian f x : Form V) - (normalHessian f y : Form V)‖ ≤ _
  rw [coe_normalHessian hx, coe_normalHessian hy, ← restrictNormal_eq, ← restrictNormal_eq,
    ← map_sub]
  exact (restrictNormal (E := E) (V := V)).le_opNorm _

theorem exists_ball_normalHessian_control {f : E × V → ℝ} {p : E × V}
    (hf : ContDiffAt ℝ 3 f p) {s : Set (E × V)} (hs : s ∈ 𝓝 p) :
    ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧ Metric.ball p r ⊆ s ∧
      (∀ x ∈ Metric.ball p r, ContDiffAt ℝ 3 f x) ∧
      ∀ x ∈ Metric.ball p r, ∀ y ∈ Metric.ball p r,
        ‖normalHessian f x - normalHessian f y‖ ≤ L * ‖x - y‖ := by
  have he : {x | ContDiffAt ℝ 3 f x} ∈ 𝓝 p := hf.eventually (by simp)
  obtain ⟨r, hr, hB, L, hL⟩ := exists_ball_lipschitz_fderiv_fderiv hf (inter_mem hs he)
  let c := ‖restrictNormal (E := E) (V := V)‖
  let k := (L : ℝ)
  refine ⟨r, c * k, hr, mul_nonneg (norm_nonneg _) L.coe_nonneg, hB.trans inter_subset_left,
    fun x hx ↦ (hB hx).2, ?_⟩
  intro x hx y hy
  have hxf : ContDiffAt ℝ 3 f x := (hB hx).2
  have hyf : ContDiffAt ℝ 3 f y := (hB hy).2
  have H : ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ k * ‖x - y‖ :=
    lipschitzOnWith_iff_norm_sub_le.mp hL hx hy
  exact (normalHessian_norm_sub_le (hxf.of_le (by norm_num)) (hyf.of_le (by norm_num))).trans
    ((mul_le_mul_of_nonneg_left H (norm_nonneg _)).trans_eq (mul_assoc c k _).symm)

end CannasHarness.Smooth.Ch27CoordinateNormalHessianControl
