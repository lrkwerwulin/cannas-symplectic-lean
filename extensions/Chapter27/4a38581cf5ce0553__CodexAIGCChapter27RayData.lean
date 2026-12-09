import CannasHarness.CodexAIGCChapter27CoordinateNormalHessian
import CannasHarness.CodexAIGCChapter27AverageLipschitz
import Mathlib.Analysis.Calculus.ContDiff.Comp

set_option autoImplicit false
set_option maxSynthPendingDepth 4
open Set
open scoped ContDiff
namespace CannasHarness.Smooth.Ch27RayData
open Ch27SymmetricDualForms Ch27CoordinateNormalDerivatives Ch27CoordinateNormalHessian
open Ch27AverageLipschitz

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem coordinate_segment_derivatives
    (f : E × V → ℝ) (u : E) (r : ℝ)
    (hsm : ∀ x ∈ Metric.ball (u,0) r, ContDiffAt ℝ 3 f x) : ∀ x ∈ Metric.ball (u,0) r, ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivAt (fun w ↦ f (x.1,w)) (normalDifferential f (x.1,t • x.2)) (t • x.2) ∧
      HasFDerivAt (fun w ↦ normalDifferential f (x.1,w))
        (normalHessian f (x.1,t • x.2) : Form V) (t • x.2) := by
  intro x hx t ht
  have hh := segment_norm_contract t ht.1 ht.2 x (u,(0 : V))
  have hz : (x.1,t • x.2) ∈ Metric.ball (u,0) r :=
    mem_ball_iff_norm.mpr (by simpa only [smul_zero] using hh.trans_lt (mem_ball_iff_norm.mp hx))
  have h := hsm _ hz
  have h₂ : ContDiffAt ℝ 2 f (x.1,t • x.2) := h.of_le (by norm_num)
  rw [coe_normalHessian h₂]
  exact ⟨coordinate_hasFDerivAt _ _ _ (h.differentiableAt (by norm_num)),
    coordinate_normalDifferential_hasFDerivAt _ _ _
      ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))⟩

end CannasHarness.Smooth.Ch27RayData
