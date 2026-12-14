import CannasHarness.Chapter30MarkedVariationalOperatorComparison

/-! The true coefficient is evaluated along the literal nonlinear
selected paths. Compact-graph oscillation on one such path and
the genuine 4/3 initial comparison imply uniform operator-norm
continuity in the initial point, and then true joint continuity. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 350000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
local notation "I" => (Icc (0 : ℝ) 1)

theorem MarkedSpatialSmallWindow.selected_coefficient_uniform_comparison
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ q ∈ Metric.closedBall c (r/2), ‖q-p‖ < d →
      ∀ t ∈ I, ‖markedSelectedVariationalCoefficient F q t-
        markedSelectedVariationalCoefficient F p t‖ ≤ ε := by
  obtain ⟨d,hd,hOsc⟩ := W.coefficient_uniform_oscillation_at_path hp hε
  refine ⟨d/2,half_pos hd,?_⟩
  intro q hq hNear t ht
  have hL := W.picard.limit_initial_comparison hq hp ht
  have hClose : ‖markedPicardLimit F q t-markedPicardLimit F p t‖ < d := hL.trans_lt <|
    (mul_lt_mul_of_pos_left hNear (by norm_num : (0:ℝ) < 4/3)).trans (by linarith only [hd])
  exact hOsc t ht (markedPicardLimit F q t) hClose

theorem MarkedSpatialSmallWindow.selected_operator_uniform_comparison
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ q ∈ Metric.closedBall c (r/2), ‖q-p‖ < d →
      ∀ t ∈ I, ‖markedSelectedVariationalOperator F q t-
        markedSelectedVariationalOperator F p t‖ ≤ (10/7:ℝ)*ε := by
  obtain ⟨d,hd,hA⟩ := W.selected_coefficient_uniform_comparison hp hε
  refine ⟨d,hd,?_⟩
  intro q hq hClose
  exact (W.actual_selected_operator_curve hp).uniform_operator_comparison
    (W.actual_selected_operator_curve hq) (W.coefficient_bound hq) hε.le (hA q hq hClose)

theorem MarkedSpatialSmallWindow.selected_operator_time_estimate
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    ‖markedSelectedVariationalOperator F p s-markedSelectedVariationalOperator F p t‖ ≤
      (5/32:ℝ)*‖s-t‖ :=
  (W.actual_selected_operator_curve hp).operator_time_estimate (W.coefficient_bound hp) hs ht

/-- Joint operator-norm continuity on the actual whole closed clock
and closed half-ball. The noncompact ambient Banach ball was not
required to have uniformly continuous derivatives. -/
theorem MarkedSpatialSmallWindow.selected_operator_continuousOn
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) :
    ContinuousOn (fun z : X × ℝ => markedSelectedVariationalOperator F z.1 z.2)
      (Metric.closedBall c (r/2) ×ˢ I) := by
  rw [Metric.continuousOn_iff]
  intro z hz ε hε
  obtain ⟨d,hd,hSpace⟩ := W.selected_operator_uniform_comparison hz.1 (half_pos hε)
  refine ⟨min d ε,lt_min hd hε,?_⟩
  intro y hy hDist
  rw [dist_eq_norm,Prod.norm_def] at hDist
  have hS : ‖y.1-z.1‖ < d :=
    ((le_max_left _ _).trans_lt hDist).trans_le (min_le_left _ _)
  have hT : ‖y.2-z.2‖ < ε :=
    ((le_max_right _ _).trans_lt hDist).trans_le (min_le_right _ _)
  have hP := hSpace y.1 hy.1 hS z.2 hz.2
  have hV := W.selected_operator_time_estimate hy.1 hy.2 hz.2
  rw [dist_eq_norm]
  calc
    _ ≤ ‖markedSelectedVariationalOperator F y.1 y.2-markedSelectedVariationalOperator F y.1 z.2‖+
          ‖markedSelectedVariationalOperator F y.1 z.2-markedSelectedVariationalOperator F z.1 z.2‖ := by
      simpa only [dist_eq_norm] using dist_triangle
        (markedSelectedVariationalOperator F y.1 y.2)
        (markedSelectedVariationalOperator F y.1 z.2)
        (markedSelectedVariationalOperator F z.1 z.2)
    _ ≤ (5/32:ℝ)*‖y.2-z.2‖+(10/7:ℝ)*(ε/2) := add_le_add hV hP
    _ < ε := by linarith only [hT,hε]

end Cannas.ActualCoisotropicAffine
