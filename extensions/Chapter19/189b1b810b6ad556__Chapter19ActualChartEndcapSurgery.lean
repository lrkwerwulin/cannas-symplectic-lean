import CannasHarness.Chapter19ActualEndpointChartWindows
import CannasHarness.Chapter19ClosedWindowCompanion
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Interval
namespace CannasHarness.Variation.Ch19ActualChartEndcapSurgery
open Ch19NativeChartAction Ch19ActualEndpointChartWindows Ch19ClosedWindowCompanion Ch19NativeEndpointRounding
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ, E)
local notation "R" => 𝓘(ℝ, ℝ)

/-- Actual coordinate left/right rounded path on a genuine chart window. -/
def leftCoordinate {γ η : ℝ → M} {p : M} {u v : ℝ}
    (_W : ChartWindow (E := E) γ η p u v) (ε : ℝ) : ℝ → E :=
  leftRounded ((chartAt E p) ∘ γ) ((chartAt E p) ∘ η) u v ε

def rightCoordinate {γ η : ℝ → M} {p : M} {u v : ℝ}
    (_W : ChartWindow (E := E) γ η p u v) (ε : ℝ) : ℝ → E :=
  rightRounded ((chartAt E p) ∘ γ) ((chartAt E p) ∘ η) u v ε

/-- TRUE manifold-valued endcap surgery by the actual inverse atlas chart. -/
def leftPatch {γ η : ℝ → M} {p : M} {u v : ℝ} (W : ChartWindow (E := E) γ η p u v) (ε : ℝ) : ℝ → M :=
  (chartAt E p).symm ∘ leftCoordinate W ε

def rightPatch {γ η : ℝ → M} {p : M} {u v : ℝ} (W : ChartWindow (E := E) γ η p u v) (ε : ℝ) : ℝ → M :=
  (chartAt E p).symm ∘ rightCoordinate W ε

variable {γ η : ℝ → M} {p : M} {u v : ℝ}

theorem leftCoordinate_ball (W : ChartWindow (E := E) γ η p u v) (ε t : ℝ) (ht : t ∈ Icc u v) :
    leftCoordinate W ε t ∈ Metric.closedBall ((chartAt E p) p) W.radius :=
  leftRounded_mem_convex _ (convex_closedBall _ _) _ _ u v ε t (W.gamma_ball ht) (W.eta_ball ht)

theorem rightCoordinate_ball (W : ChartWindow (E := E) γ η p u v) (ε t : ℝ) (ht : t ∈ Icc u v) :
    rightCoordinate W ε t ∈ Metric.closedBall ((chartAt E p) p) W.radius :=
  rightRounded_mem_convex _ (convex_closedBall _ _) _ _ u v ε t (W.gamma_ball ht) (W.eta_ball ht)

theorem leftPatch_eq_gamma (W : ChartWindow (E := E) γ η p u v) (ε t : ℝ) (hε : 0 < ε)
    (ht : t ∈ Icc u v) (hl : t ≤ u + ε) : leftPatch W ε t = γ t := by
  change (chartAt E p).symm (rounded ((chartAt E p) ∘ γ)
    (leftCompanion ((chartAt E p) ∘ γ) ((chartAt E p) ∘ η) u v) u v ε t) = γ t
  rw [rounded_eq_reference_left _ _ u v ε t hε hl]
  exact (chartAt E p).left_inv (W.gamma_source ht)

theorem rightPatch_eq_gamma (W : ChartWindow (E := E) γ η p u v) (ε t : ℝ) (hε : 0 < ε)
    (ht : t ∈ Icc u v) (hr : v - ε ≤ t) : rightPatch W ε t = γ t := by
  change (chartAt E p).symm (rounded ((chartAt E p) ∘ γ)
    (rightCompanion ((chartAt E p) ∘ γ) ((chartAt E p) ∘ η) u v) u v ε t) = γ t
  rw [rounded_eq_reference_right _ _ u v ε t hε hr]
  exact (chartAt E p).left_inv (W.gamma_source ht)

theorem leftPatch_eq_eta (W : ChartWindow (E := E) γ η p u v) (ε t : ℝ) (hε : 0 < ε)
    (hsmall : ε < (v - u) / 12) (ht : t ∈ Icc u v)
    (hl : u + 2 * ε ≤ t) (hr : t ≤ u + (v - u) / 3) : leftPatch W ε t = η t := by
  change (chartAt E p).symm (leftRounded _ _ u v ε t) = η t
  rw [leftRounded_eq_eta _ _ u v ε t W.lt hε hsmall hl hr]
  exact (chartAt E p).left_inv (W.eta_source ht)

theorem rightPatch_eq_eta (W : ChartWindow (E := E) γ η p u v) (ε t : ℝ) (hε : 0 < ε)
    (hsmall : ε < (v - u) / 12) (ht : t ∈ Icc u v)
    (hl : u + 2 * (v - u) / 3 ≤ t) (hr : t ≤ v - 2 * ε) : rightPatch W ε t = η t := by
  change (chartAt E p).symm (rightRounded _ _ u v ε t) = η t
  rw [rightRounded_eq_eta _ _ u v ε t W.lt hε hsmall hl hr]
  exact (chartAt E p).left_inv (W.eta_source ht)

/-- TRUE local equality to eta around a FIXED left seam, not merely
pointwise equality or an assumption that the splice is smooth. -/
theorem leftPatch_eventually_eta_seam (W : ChartWindow (E := E) γ η p u v) (ε : ℝ) (hε : 0 < ε)
    (hsmall : ε < (v - u) / 12) : leftPatch W ε =ᶠ[𝓝 (u + (v - u) / 4)] η := by
  have hw := W.lt
  filter_upwards [Ioo_mem_nhds (show u + (v - u) / 5 < u + (v - u) / 4 by linarith)
    (show u + (v - u) / 4 < u + (v - u) / 3 by linarith)] with t ht
  exact leftPatch_eq_eta W ε t hε hsmall ⟨by linarith [ht.1], by linarith [ht.2]⟩
    (by linarith [ht.1]) ht.2.le

theorem rightPatch_eventually_eta_seam (W : ChartWindow (E := E) γ η p u v) (ε : ℝ) (hε : 0 < ε)
    (hsmall : ε < (v - u) / 12) : rightPatch W ε =ᶠ[𝓝 (v - (v - u) / 4)] η := by
  have hw := W.lt
  filter_upwards [Ioo_mem_nhds (show u + 2 * (v - u) / 3 < v - (v - u) / 4 by linarith)
    (show v - (v - u) / 4 < v - (v - u) / 5 by linarith)] with t ht
  exact rightPatch_eq_eta W ε t hε hsmall ⟨by linarith [ht.1], by linarith [ht.2]⟩
    ht.1.le (by linarith [ht.2])

variable [IsManifold 𝓘(ℝ, E) ∞ M]

theorem leftPatch_smooth (W : ChartWindow (E := E) γ η p u v) (ε : ℝ) (hε : 0 < ε) :
    ContMDiffOn R I ∞ (leftPatch W ε) (Icc u v) := by
  have hy : ContDiffOn ℝ ∞ (leftCoordinate W ε) (Icc u v) :=
    leftRounded_smooth _ _ u v ε hε W.gamma_smooth W.eta_smooth
  exact (contMDiffOn_chart_symm (n := ∞) (x := p)).comp hy.contMDiffOn
    (fun t ht => W.closedBall_subset (leftCoordinate_ball W ε t ht))

theorem rightPatch_smooth (W : ChartWindow (E := E) γ η p u v) (ε : ℝ) (hε : 0 < ε) :
    ContMDiffOn R I ∞ (rightPatch W ε) (Icc u v) := by
  have hy : ContDiffOn ℝ ∞ (rightCoordinate W ε) (Icc u v) :=
    rightRounded_smooth _ _ u v ε hε W.gamma_smooth W.eta_smooth
  exact (contMDiffOn_chart_symm (n := ∞) (x := p)).comp hy.contMDiffOn
    (fun t ht => W.closedBall_subset (rightCoordinate_ball W ε t ht))

variable [FiniteDimensional ℝ E]

/-- Derived actual manifold-Lagrangian bound for ALL left rounded phases
and eta phases in this genuine window. Artificial endpoint matching,
global chart extension and analytic bound witnesses are NOT inputs. -/
theorem exists_left_chart_phase_action_bound (L : TangentBundle I M → ℝ) (hL : Continuous L)
    (W : ChartWindow (E := E) γ η p u v) (hu : η u = γ u) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ t ∈ Icc u v,
      ‖chartLagrangian L p (leftCoordinate W ε t, derivWithin (leftCoordinate W ε) (Icc u v) t)‖ ≤ C ∧
      ‖chartLagrangian L p (((chartAt E p) ∘ η) t, derivWithin ((chartAt E p) ∘ η) (Icc u v) t)‖ ≤ C := by
  obtain ⟨V, hV, hb⟩ := exists_leftRounded_phase_bound _ _ u v W.lt W.gamma_smooth W.eta_smooth (congrArg (chartAt E p) hu)
  obtain ⟨D, hD, hd⟩ := exists_common_C1_bound _ _ u v W.lt W.gamma_smooth W.eta_smooth
  obtain ⟨C, hC, hc⟩ := chartLagrangian_bound_compact L hL p _ (isCompact_closedBall _ _) W.closedBall_subset (max V D)
  refine ⟨C, hC, ?_⟩
  intro ε hε t ht
  exact ⟨hc _ (leftCoordinate_ball W ε t ht) _ ((hb ε hε t ht).2.trans (le_max_left _ _)),
    hc _ (W.eta_ball ht) _ ((hd t ht).2.2.2.trans (le_max_right _ _))⟩

theorem exists_right_chart_phase_action_bound (L : TangentBundle I M → ℝ) (hL : Continuous L)
    (W : ChartWindow (E := E) γ η p u v) (hv : η v = γ v) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ t ∈ Icc u v,
      ‖chartLagrangian L p (rightCoordinate W ε t, derivWithin (rightCoordinate W ε) (Icc u v) t)‖ ≤ C ∧
      ‖chartLagrangian L p (((chartAt E p) ∘ η) t, derivWithin ((chartAt E p) ∘ η) (Icc u v) t)‖ ≤ C := by
  obtain ⟨V, hV, hb⟩ := exists_rightRounded_phase_bound _ _ u v W.lt W.gamma_smooth W.eta_smooth (congrArg (chartAt E p) hv)
  obtain ⟨D, hD, hd⟩ := exists_common_C1_bound _ _ u v W.lt W.gamma_smooth W.eta_smooth
  obtain ⟨C, hC, hc⟩ := chartLagrangian_bound_compact L hL p _ (isCompact_closedBall _ _) W.closedBall_subset (max V D)
  refine ⟨C, hC, ?_⟩
  intro ε hε t ht
  exact ⟨hc _ (rightCoordinate_ball W ε t ht) _ ((hb ε hε t ht).2.trans (le_max_left _ _)),
    hc _ (W.eta_ball ht) _ ((hd t ht).2.2.2.trans (le_max_right _ _))⟩

#print axioms leftCoordinate_ball
#print axioms rightCoordinate_ball
#print axioms leftPatch_smooth
#print axioms rightPatch_smooth
#print axioms leftPatch_eventually_eta_seam
#print axioms rightPatch_eventually_eta_seam
#print axioms exists_left_chart_phase_action_bound
#print axioms exists_right_chart_phase_action_bound
end CannasHarness.Variation.Ch19ActualChartEndcapSurgery
