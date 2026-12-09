import CannasHarness.CodexAIGCChapter27FrechetMorseChart
import CannasHarness.CodexAIGCChapter27SegmentIntegrable

set_option autoImplicit false
set_option maxSynthPendingDepth 4
set_option synthInstance.maxHeartbeats 60000
set_option maxHeartbeats 400000
open Set MeasureTheory
namespace CannasHarness.Smooth.Ch27AutomaticMorseChart
open Ch27SymmetricDualForms Ch27AveragedNormalForm Ch27DualChosenBranch
open Ch27FrechetMorseChart Ch27SegmentIntegrable

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
local notation "SF" => (symmetricForms V : Type _)

/-- Actual fiber coordinates with the quadratic normal form, for the given
normal-variable first and second derivatives and local regularity bounds. -/
theorem exists_frechet_quadratic_chart_of_local_lipschitz
    (f : E × V → ℝ) (P : E × V → Dual V) (H : E × V → SF)
    (u : E) (r L : ℝ) (hr : 0 < r) (hL : 0 ≤ L)
    (D : V ≃L[ℝ] Dual V) (hD : ∀ x y, D x y = D y x)
    (hcenter : (2⁻¹ : ℝ) • H (u, 0) = center D hD)
    (hLip : ∀ x ∈ Metric.ball (u, 0) r, ∀ y ∈ Metric.ball (u, 0) r,
      ‖H x - H y‖ ≤ L * ‖x - y‖)
    (hDer : ∀ x ∈ Metric.ball (u, 0) r, ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivAt (fun w ↦ f (x.1,w)) (P (x.1,t • x.2)) (t • x.2) ∧
      HasFDerivAt (fun w ↦ P (x.1,w)) (H (x.1,t • x.2) : Form V) (t • x.2))
    (hcrit : ∀ x : E × V, x ∈ Metric.ball (u, 0) r → P (x.1, 0) = 0) :
    ∃ e : OpenPartialHomeomorph (E × V) (E × V),
      (u, 0) ∈ e.target ∧ e.source ⊆ Metric.ball (u, 0) r ∧
      (∀ b : E, e (b, 0) = (b, 0)) ∧
      (∀ y ∈ e.target, (e.symm y).1 = y.1) ∧
      ∀ y ∈ e.target, f (e.symm y) - f (y.1, 0) = D y.2 y.2 := by
  exact exists_frechet_quadratic_chart f P H u r L hr hL D hD hcenter hLip hDer hcrit
    (fun x hx ↦ (segment_hessian_integrable H u r L hL hLip x hx).1)
    (fun x hx ↦ (segment_hessian_integrable H u r L hL hLip x hx).2)

end CannasHarness.Smooth.Ch27AutomaticMorseChart
