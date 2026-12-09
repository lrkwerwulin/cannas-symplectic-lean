import CannasHarness.CodexAIGCChapter27AveragedMorseChart
import CannasHarness.CodexAIGCChapter27FrechetAveragedRemainder
import CannasHarness.CodexAIGCChapter27AverageLipschitz

set_option autoImplicit false
set_option maxSynthPendingDepth 4
set_option synthInstance.maxHeartbeats 60000
set_option maxHeartbeats 400000
open Set MeasureTheory
namespace CannasHarness.Smooth.Ch27FrechetMorseChart
open Ch27SymmetricDualForms Ch27AveragedNormalForm Ch27DualChosenBranch
open Ch27AveragedMorseChart Ch27FrechetAveragedRemainder Ch27AverageLipschitz

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
local notation "SF" => (symmetricForms V : Type _)

/-- Actual fiber coordinates with the quadratic normal form, for the given
normal-variable first and second derivatives and local regularity bounds. -/
theorem exists_frechet_quadratic_chart
    (f : E × V → ℝ) (P : E × V → Dual V) (H : E × V → SF)
    (u : E) (r L : ℝ) (hr : 0 < r) (hL : 0 ≤ L)
    (D : V ≃L[ℝ] Dual V) (hD : ∀ x y, D x y = D y x)
    (hcenter : (2⁻¹ : ℝ) • H (u, 0) = center D hD)
    (hLip : ∀ x ∈ Metric.ball (u, 0) r, ∀ y ∈ Metric.ball (u, 0) r,
      ‖H x - H y‖ ≤ L * ‖x - y‖)
    (hDer : ∀ x ∈ Metric.ball (u, 0) r, ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivAt (fun w ↦ f (x.1,w)) (P (x.1,t • x.2)) (t • x.2) ∧
      HasFDerivAt (fun w ↦ P (x.1,w)) (H (x.1,t • x.2) : Form V) (t • x.2))
    (hcrit : ∀ x : E × V, x ∈ Metric.ball (u, 0) r → P (x.1, 0) = 0)
    (hi : ∀ x ∈ Metric.ball (u, 0) r,
      IntervalIntegrable (fun t : ℝ ↦ (H (x.1,t • x.2) : Form V) x.2 x.2) volume 0 1)
    (hw : ∀ x ∈ Metric.ball (u, 0) r,
      IntervalIntegrable (fun t : ℝ ↦ (1 - t) • H (x.1,t • x.2)) volume 0 1) :
    ∃ e : OpenPartialHomeomorph (E × V) (E × V),
      (u, 0) ∈ e.target ∧ e.source ⊆ Metric.ball (u, 0) r ∧
      (∀ b : E, e (b, 0) = (b, 0)) ∧
      (∀ y ∈ e.target, (e.symm y).1 = y.1) ∧
      ∀ y ∈ e.target, f (e.symm y) - f (y.1, 0) = D y.2 y.2 := by
  refine exists_averaged_quadratic_chart f H u r L hr hL D hD
    ((normalAverage_at_zero H u).trans hcenter) ?_ ?_
  · intro x hx y hy
    exact normalAverage_norm_sub_le H u r L hL hLip x y hx hy (hw x hx) (hw y hy)
  · intro x hx
    exact (frechet_diagonal_normalAverage_eq f (fun w ↦ P (x.1,w)) H x.1 x.2
      (fun t ht ↦ (hDer x hx t ht).1) (fun t ht ↦ (hDer x hx t ht).2)
      (hcrit x hx) (hi x hx) (hw x hx)).symm

end CannasHarness.Smooth.Ch27FrechetMorseChart
