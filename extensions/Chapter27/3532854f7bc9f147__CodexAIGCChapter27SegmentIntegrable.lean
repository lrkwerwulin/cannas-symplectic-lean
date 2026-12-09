import CannasHarness.CodexAIGCChapter27AverageLipschitz
import CannasHarness.CodexAIGCChapter27AveragedFormEval

set_option autoImplicit false
set_option maxSynthPendingDepth 4
open Set MeasureTheory
namespace CannasHarness.Smooth.Ch27SegmentIntegrable
open Ch27SymmetricDualForms Ch27AverageLipschitz Ch27AveragedFormEval

variable {E V : Type*} [NormedAddCommGroup E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "SF" => (symmetricForms V : Type _)

/-- Local Lipschitz control makes the genuine normal Hessian continuous along each
whole segment, which stays in the same product ball. -/
theorem segment_hessian_continuousOn
    (H : E × V → SF) (u : E) (r L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ x ∈ Metric.ball (u, 0) r, ∀ y ∈ Metric.ball (u, 0) r,
      ‖H x - H y‖ ≤ L * ‖x - y‖)
    (x : E × V) (hx : x ∈ Metric.ball (u, 0) r) :
    ContinuousOn (fun t : ℝ ↦ H (x.1, t • x.2)) (uIcc (0 : ℝ) 1) := by
  let K : NNReal := ⟨L, hL⟩
  have hH : LipschitzOnWith K H (Metric.ball (u, 0) r) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro a ha b hb
    change dist (H a) (H b) ≤ L * dist a b
    simpa only [dist_eq_norm] using hLip a ha b hb
  apply hH.continuousOn.comp
    (continuous_const.prodMk (continuous_id.smul continuous_const)).continuousOn
  intro t ht
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  change (x.1, t • x.2) ∈ Metric.ball (u, 0) r
  apply mem_ball_iff_norm.mpr
  have hh := segment_norm_contract t ht.1 ht.2 x (u, (0 : V))
  exact (by simpa only [smul_zero] using hh.trans_lt (mem_ball_iff_norm.mp hx))

theorem segment_hessian_integrable
    (H : E × V → SF) (u : E) (r L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ x ∈ Metric.ball (u, 0) r, ∀ y ∈ Metric.ball (u, 0) r,
      ‖H x - H y‖ ≤ L * ‖x - y‖)
    (x : E × V) (hx : x ∈ Metric.ball (u, 0) r) :
    IntervalIntegrable (fun t : ℝ ↦ (H (x.1,t • x.2) : Form V) x.2 x.2) volume 0 1 ∧
    IntervalIntegrable (fun t : ℝ ↦ (1 - t) • H (x.1,t • x.2)) volume 0 1 := by
  have h := segment_hessian_continuousOn H u r L hL hLip x hx
  have hd : ContinuousOn (fun t : ℝ ↦ (H (x.1,t • x.2) : Form V) x.2 x.2)
      (uIcc (0 : ℝ) 1) := (evalAt x.2).continuous.comp_continuousOn h
  have hw : ContinuousOn (fun t : ℝ ↦ (1 - t) • H (x.1,t • x.2))
      (uIcc (0 : ℝ) 1) := (continuous_const.sub continuous_id).continuousOn.smul h
  exact ⟨hd.intervalIntegrable, hw.intervalIntegrable⟩

end CannasHarness.Smooth.Ch27SegmentIntegrable
