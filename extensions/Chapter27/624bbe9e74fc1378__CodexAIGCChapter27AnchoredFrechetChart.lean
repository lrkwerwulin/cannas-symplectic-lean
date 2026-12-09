import CannasHarness.CodexAIGCChapter27AnchoredAveragedChart
import CannasHarness.CodexAIGCChapter27FrechetAveragedRemainder
import CannasHarness.CodexAIGCChapter27SegmentIntegrable

set_option autoImplicit false
set_option maxSynthPendingDepth 4
open Set
namespace CannasHarness.Smooth.Ch27AnchoredFrechetChart
open Ch27SymmetricDualForms Ch27AveragedNormalForm Ch27DualChosenBranch
open Ch27AnchoredQuadraticChart Ch27AnchoredAveragedChart
open Ch27FrechetAveragedRemainder Ch27AverageLipschitz Ch27SegmentIntegrable

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "SF" => (symmetricForms V : Type _)

/-- Data from the first and second vertical derivatives of the actual function. -/
structure NormalTaylorInputs (f : E × V → ℝ) (P : E × V → Dual V) (H : E × V → SF)
    (u : E) (r L : ℝ) : Prop where
  lip : ∀ x ∈ Metric.ball (u, 0) r, ∀ y ∈ Metric.ball (u, 0) r,
    ‖H x - H y‖ ≤ L * ‖x - y‖
  derivatives : ∀ x ∈ Metric.ball (u, 0) r, ∀ t ∈ Icc (0 : ℝ) 1,
    HasFDerivAt (fun w ↦ f (x.1,w)) (P (x.1,t • x.2)) (t • x.2) ∧
    HasFDerivAt (fun w ↦ P (x.1,w)) (H (x.1,t • x.2) : Form V) (t • x.2)
  critical : ∀ x : E × V, x ∈ Metric.ball (u, 0) r → P (x.1, 0) = 0

variable [CompleteSpace E] [CompleteSpace V]

theorem exists_anchored_frechet_chart
    (f : E × V → ℝ) (P : E × V → Dual V) (H : E × V → SF)
    (u : E) (r L : ℝ) (hr : 0 < r) (hL : 0 ≤ L)
    (D : V ≃L[ℝ] Dual V) (hD : ∀ x y, D x y = D y x)
    (hcenter : (2⁻¹ : ℝ) • H (u, 0) = center D hD)
    (data : NormalTaylorInputs f P H u r L) :
    Nonempty (AnchoredChart f (fun z ↦ D z z) u (Metric.ball (u,0) r)) := by
  refine exists_anchored_averaged_chart f H u r L hr hL D hD
    ((normalAverage_at_zero H u).trans hcenter) ?_ ?_
  · intro x hx y hy
    exact normalAverage_norm_sub_le H u r L hL data.lip x y hx hy
      (segment_hessian_integrable H u r L hL data.lip x hx).2
      (segment_hessian_integrable H u r L hL data.lip y hy).2
  · intro x hx
    obtain ⟨hi,hw⟩ := segment_hessian_integrable H u r L hL data.lip x hx
    exact (frechet_diagonal_normalAverage_eq f (fun w ↦ P (x.1,w)) H x.1 x.2
      (fun t ht ↦ (data.derivatives x hx t ht).1) (fun t ht ↦ (data.derivatives x hx t ht).2)
      (data.critical x hx) hi hw).symm

end CannasHarness.Smooth.Ch27AnchoredFrechetChart
