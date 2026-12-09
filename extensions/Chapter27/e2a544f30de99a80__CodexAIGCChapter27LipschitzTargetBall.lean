import Mathlib.Analysis.Normed.Operator.Bilinear

set_option autoImplicit false
open Set
namespace CannasHarness.Smooth.Ch27LipschitzTargetBall

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- A smaller actual ball is sent to any open target containing the image of
its center, using only the one-center restriction of the norm estimate. -/
theorem exists_ball_mapsTo (F : X → Y) (c : X) (r L : ℝ)
    (hr : 0 < r) (hL : 0 ≤ L) (U : Set Y) (hU : IsOpen U) (hc : F c ∈ U)
    (hF : ∀ x ∈ Metric.ball c r, ‖F x - F c‖ ≤ L * ‖x - c‖) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ MapsTo F (Metric.ball c δ) U := by
  obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp hU (F c) hc
  have hp : 0 < L + 1 := by linarith
  let δ := min r (ε / (L + 1))
  have hδ : 0 < δ := lt_min hr (div_pos hε hp)
  have hdr : δ ≤ r := min_le_left _ _
  have hde : δ * (L + 1) ≤ ε :=
    (le_div_iff₀ hp).mp (min_le_right _ _)
  have hstrict : L * δ < ε := by nlinarith only [hδ, hde]
  refine ⟨δ, hδ, hdr, ?_⟩
  intro x hx
  have hxn : ‖x - c‖ < δ := mem_ball_iff_norm.mp hx
  have hxr : x ∈ Metric.ball c r := mem_ball_iff_norm.mpr (hxn.trans_le hdr)
  apply he
  apply mem_ball_iff_norm.mpr
  exact ((hF x hxr).trans (mul_le_mul_of_nonneg_left hxn.le hL)).trans_lt hstrict

end CannasHarness.Smooth.Ch27LipschitzTargetBall
