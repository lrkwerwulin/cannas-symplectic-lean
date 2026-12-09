import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Operator.Bilinear

set_option autoImplicit false
open Set Topology Filter Asymptotics
namespace CannasHarness.Smooth.Ch27LipschitzActionChart

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem vertical_remainder_bound
    (a : E × V → V →L[ℝ] V) (x y : E × V) :
    ‖(a x - ContinuousLinearMap.id ℝ V) x.2 -
      (a y - ContinuousLinearMap.id ℝ V) y.2‖ ≤
      ‖a x - ContinuousLinearMap.id ℝ V‖ * ‖x.2 - y.2‖ + ‖a x - a y‖ * ‖y.2‖ := by
  have he : (a x - ContinuousLinearMap.id ℝ V) x.2 -
        (a y - ContinuousLinearMap.id ℝ V) y.2 =
      (a x - ContinuousLinearMap.id ℝ V) (x.2 - y.2) + (a x - a y) y.2 := by
    simp only [map_sub, sub_apply]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    ((a x - ContinuousLinearMap.id ℝ V).le_opNorm _)
    ((a x - a y).le_opNorm _))

/-- A Lipschitz operator coefficient, normalized at a point of the zero
section, changes the normal coordinates with genuine strict derivative I. -/
theorem actionChart_hasStrictFDerivAt
    (a : E × V → V →L[ℝ] V) (u : E) (r L : ℝ)
    (hr : 0 < r) (hL : 0 ≤ L) (ha : a (u, 0) = ContinuousLinearMap.id ℝ V)
    (hlip : ∀ x ∈ Metric.ball (u, 0) r, ∀ y ∈ Metric.ball (u, 0) r,
      ‖a x - a y‖ ≤ L * ‖x - y‖) :
    HasStrictFDerivAt (fun x : E × V ↦ (x.1, a x x.2))
      (ContinuousLinearMap.id ℝ (E × V)) (u, 0) := by
  let c : E × V := (u, 0)
  let g : E × V → E × V := fun x ↦ (0, (a x - ContinuousLinearMap.id ℝ V) x.2)
  have hg : HasStrictFDerivAt g (0 : (E × V) →L[ℝ] (E × V)) c := by
    rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hden : 0 < 2 * (L + 1) := by positivity
    let δ := min r (ε / (2 * (L + 1)))
    have hδ : 0 < δ := lt_min hr (div_pos hε hden)
    have hδr : δ ≤ r := min_le_left _ _
    have hδε : 2 * L * δ ≤ ε := by
      have h₀ : δ * (2 * (L + 1)) ≤ ε :=
        (le_div_iff₀ hden).mp (min_le_right _ _)
      nlinarith only [h₀, hδ.le]
    refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, ?_⟩
    intro p hp
    rw [dist_eq_norm] at hp
    have hx : ‖p.1 - c‖ < δ := (norm_fst_le (p - (c, c))).trans_lt hp
    have hy : ‖p.2 - c‖ < δ := (norm_snd_le (p - (c, c))).trans_lt hp
    have hx' : p.1 ∈ Metric.ball (u, 0) r := mem_ball_iff_norm.mpr (hx.trans_le hδr)
    have hy' : p.2 ∈ Metric.ball (u, 0) r := mem_ball_iff_norm.mpr (hy.trans_le hδr)
    have hc' : c ∈ Metric.ball (u, 0) r := Metric.mem_ball_self hr
    have hAx : ‖a p.1 - ContinuousLinearMap.id ℝ V‖ ≤ L * δ := by
      rw [← ha]
      exact (hlip p.1 hx' c hc').trans (mul_le_mul_of_nonneg_left hx.le hL)
    have hAy : ‖p.2.2‖ ≤ δ := by
      have h := (norm_snd_le (p.2 - c)).trans hy.le
      simpa only [c, Prod.snd_sub, sub_zero] using h
    have hz : ‖p.1.2 - p.2.2‖ ≤ ‖p.1 - p.2‖ := norm_snd_le (p.1 - p.2)
    simp only [zero_apply, sub_zero, g, Prod.mk_sub_mk,
      Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    calc
      _ ≤ ‖a p.1 - ContinuousLinearMap.id ℝ V‖ * ‖p.1.2 - p.2.2‖ +
          ‖a p.1 - a p.2‖ * ‖p.2.2‖ := vertical_remainder_bound a p.1 p.2
      _ ≤ (L * δ) * ‖p.1 - p.2‖ + (L * ‖p.1 - p.2‖) * δ := by
        exact add_le_add
          (mul_le_mul hAx hz (norm_nonneg _) (mul_nonneg hL hδ.le))
          (mul_le_mul (hlip p.1 hx' p.2 hy') hAy (norm_nonneg _)
            (mul_nonneg hL (norm_nonneg _)))
      _ = (2 * L * δ) * ‖p.1 - p.2‖ := by ring
      _ ≤ ε * ‖p.1 - p.2‖ := mul_le_mul_of_nonneg_right hδε (norm_nonneg _)
  have hId := (ContinuousLinearMap.id ℝ (E × V)).hasStrictFDerivAt (x := c)
  have hsum := hId.add hg
  have he : (fun x : E × V ↦ (ContinuousLinearMap.id ℝ (E × V)) x + g x) =
      (fun x : E × V ↦ (x.1, a x x.2)) := by
    funext x
    apply Prod.ext
    · simp [g]
    · simp only [ContinuousLinearMap.id_apply, g, Prod.snd_add, sub_apply]
      simp
  change HasStrictFDerivAt (fun x ↦ (ContinuousLinearMap.id ℝ (E × V)) x + g x) _ c at hsum
  rw [he, add_zero] at hsum
  exact hsum

end CannasHarness.Smooth.Ch27LipschitzActionChart
