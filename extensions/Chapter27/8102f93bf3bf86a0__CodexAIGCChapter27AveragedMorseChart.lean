import CannasHarness.CodexAIGCChapter27AveragedOperator
import CannasHarness.CodexAIGCChapter27RestrictedQuadraticChart
import CannasHarness.CodexAIGCChapter27LipschitzTargetBall

set_option autoImplicit false
set_option maxSynthPendingDepth 4
set_option synthInstance.maxHeartbeats 60000
set_option maxHeartbeats 400000
open Set
namespace CannasHarness.Smooth.Ch27AveragedMorseChart
open Ch27SymmetricDualForms Ch27AveragedNormalForm Ch27DualChosenBranch Ch27DualBranchProperties
open Ch27AveragedOperator

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
local notation "SF" => (symmetricForms V : Type _)

/-- Actual fiber-preserving quadratic coordinates from a symmetric averaged
normal coefficient satisfying the previously verified analytic conditions. -/
theorem exists_averaged_quadratic_chart
    (f : E × V → ℝ) (H : E × V → SF) (u : E) (r L : ℝ) (hr : 0 < r) (hL : 0 ≤ L)
    (D : V ≃L[ℝ] Dual V) (hD : ∀ z w, D z w = D w z)
    (hc : normalAverage H u 0 = center D hD)
    (havg : ∀ x ∈ Metric.ball (u, 0) r, ∀ y ∈ Metric.ball (u, 0) r,
      ‖normalAverage H x.1 x.2 - normalAverage H y.1 y.2‖ ≤ L * ‖x - y‖)
    (hdiag : ∀ x ∈ Metric.ball (u, 0) r,
      f x - f (x.1, 0) = (normalAverage H x.1 x.2 : Form V) x.2 x.2) :
    ∃ e : OpenPartialHomeomorph (E × V) (E × V),
      (u, 0) ∈ e.target ∧ e.source ⊆ Metric.ball (u, 0) r ∧
      (∀ b : E, e (b, 0) = (b, 0)) ∧
      (∀ y ∈ e.target, (e.symm y).1 = y.1) ∧
      ∀ y ∈ e.target, f (e.symm y) - f (y.1, 0) = D y.2 y.2 := by
  let c : E × V := (u, 0)
  let A (x : E × V) : SF := normalAverage H x.1 x.2
  have hcA : A c ∈ (dualBranch D hD).target := by
    change normalAverage H u 0 ∈ (dualBranch D hD).target
    rw [hc]
    exact center_mem_target D hD
  have hcr : c ∈ Metric.ball c r := Metric.mem_ball_self hr
  obtain ⟨δ, hd, hdr, hmaps⟩ := Ch27LipschitzTargetBall.exists_ball_mapsTo
    (Y := SF) A c r L hr hL (dualBranch D hD).target
    (dualBranch D hD).open_target hcA (fun x hx ↦ havg x hx c hcr)
  have hrsub : Metric.ball c δ ⊆ Metric.ball c r := Metric.ball_subset_ball hdr
  let a := coefficient D hD H
  let K : Dual V →L[ℝ] V := D.symm
  have ha : a (u, 0) = ContinuousLinearMap.id ℝ V := coefficient_center D hD H u hc
  have haLip : ∀ x ∈ Metric.ball c δ, ∀ y ∈ Metric.ball c δ,
      ‖a x - a y‖ ≤ (‖K‖ * L) * ‖x - y‖ := by
    intro x hx y hy
    refine (coefficient_norm_sub_le D hD H x y (hmaps hx) (hmaps hy)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (havg _ (hrsub hx) _ (hrsub hy)) (norm_nonneg _)
  have hQ : ∀ x ∈ Metric.ball c δ, f x - f (x.1, 0) = D (a x x.2) (a x x.2) :=
    fun x hx ↦ (hdiag x (hrsub hx)).trans (coefficient_pairing D hD H x (hmaps hx))
  obtain ⟨e, hcenter, hsub, hz, hf, he⟩ :=
    Ch27RestrictedQuadraticChart.exists_restricted_quadratic_chart
      f (fun z ↦ D z z) a u δ (‖K‖ * L) hd (mul_nonneg (norm_nonneg _) hL) ha haLip hQ
  exact ⟨e, hcenter, hsub.trans hrsub, hz, hf, he⟩

end CannasHarness.Smooth.Ch27AveragedMorseChart
