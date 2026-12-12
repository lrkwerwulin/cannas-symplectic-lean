import CannasHarness.Chapter06RiemannianBasedNormalCarrier
import CannasHarness.Chapter06RiemannianNearestOrthogonality

/-! At a varying base point in a single original chart, the true short
radial geodesic minimizes distance over every finite piecewise-C¹
competitor. First exit is applied to the entire concatenated path. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold ENNReal Interval
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

omit [IsManifold IE ∞ M] in
theorem OriginalPiecewiseC1.continuousOn_interval {γ : ℝ → M} {a b : ℝ}
    (h : OriginalPiecewiseC1 (E := E) γ a b) : ContinuousOn γ (Icc a b) := by
  induction h with
  | segment _ hmd => exact hmd.continuousOn
  | @join a m b hL hR hl hr =>
    rw [← Icc_union_Icc_eq_Icc hL.ordered hR.ordered]
    exact hl.union_of_isClosed hr isClosed_Icc isClosed_Icc

variable [FiniteDimensional ℝ E] [T2Space M]
variable {G : SmoothRiemannianMetric E M} {p : M} {A : ActualChartSprayGerm G p} {q : E}
variable (B : ActualBasedNormalBall G p A q)

theorem ActualBasedNormalBall.closed_segment_length_bound (γ : ℝ → M) {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn IR IE 1 γ (Icc a b)) (hC : MapsTo γ (Icc a b) B.closedImage) :
    ENNReal.ofReal (anchorRadialNorm G p q (B.log (γ b))) ≤
      ENNReal.ofReal (anchorRadialNorm G p q (B.log (γ a))) + intrinsicELength G γ a b := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  let c := extChartAt IE p
  let y : ℝ → E := fun s => A.exp (q,B.log (γ s))
  obtain ⟨hW,hU,hEq⟩ := B.chart_log_on_path γ (Icc a b) hγ hC
  have hY : ContDiffOn ℝ 1 y (Icc a b) :=
    (A.exp_smooth.of_le (by simp)).comp (contDiffOn_const.prodMk hW) hU
  have hYT : MapsTo y (Icc a b) c.target := fun s hs =>
    A.unitPhase_stays (hU s hs) (show (1:ℝ) ∈ Ioo (-2:ℝ) 2 by constructor <;> norm_num)
  have hL := intrinsicELength_of_chart G p γ y hab hY hYT hEq
  have hR := A.radial_length_comparison (actual_chart_metric G p) q (B.log ∘ γ) hab hW hU
  change anchorRadialNorm G p q (B.log (γ b)) - anchorRadialNorm G p q (B.log (γ a)) ≤
    chartPathLength (chartGram G p) y a b at hR
  have hpos : 0 ≤ chartPathLength (chartGram G p) y a b :=
    intervalIntegral.integral_nonneg_of_forall hab.le (fun _ => Real.sqrt_nonneg _)
  rw [hL,← ENNReal.ofReal_add (anchorRadialNorm_nonneg G p q _) hpos]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem ActualBasedNormalBall.closed_piecewise_length_bound (γ : ℝ → M) {a b : ℝ}
    (h : OriginalPiecewiseC1 (E := E) γ a b) (hC : MapsTo γ (Icc a b) B.closedImage) :
    ENNReal.ofReal (anchorRadialNorm G p q (B.log (γ b))) ≤
      ENNReal.ofReal (anchorRadialNorm G p q (B.log (γ a))) + intrinsicELength G γ a b := by
  induction h with
  | segment ha hγ => exact B.closed_segment_length_bound γ ha hγ hC
  | @join a m b h1 h2 hl hr =>
    have hl' := hl (fun _ ht => hC (Icc_subset_Icc le_rfl h2.ordered ht))
    have hr' := hr (fun _ ht => hC (Icc_subset_Icc h1.ordered le_rfl ht))
    exact hr'.trans (by
      rw [← intrinsicELength_add G γ h1.ordered h2.ordered,← add_assoc]
      exact add_le_add_left hl' _)

theorem ActualBasedNormalBall.short_radial_is_actual_distance {v : E}
    (hv : v ∈ Metric.ball (0:E) B.radius) (hδ : anchorRadialNorm G p q v ≤ B.barrier) :
    originalPiecewiseEDist G ((extChartAt IE p).symm q) (B.point v) =
      ENNReal.ofReal (anchorRadialNorm G p q v) := by
  have hv' := Metric.ball_subset_closedBall hv
  apply le_antisymm
  · have hG := actual_geodesic_competitor_distance_le A (B.closed_unit v hv')
    simpa only [ActualBasedNormalBall.point,Function.comp_apply,B.apply_eq,anchorRadialNorm,phaseEnergy] using hG
  · apply le_sInf
    rintro _ ⟨γ,hγ,h0,h1,rfl⟩
    have hLog0 : B.log (γ 0) = 0 := by
      rw [h0,← B.point_zero,B.log_point (Metric.mem_closedBall_self B.radius_pos.le)]
    by_cases hI : MapsTo γ (Icc (0:ℝ) 1) B.inside
    · have hC := B.closed_piecewise_length_bound γ hγ (fun _ ht => B.inside_subset_closed (hI ht))
      simpa only [hLog0,anchorRadialNorm_zero,ENNReal.ofReal_zero,zero_add,h1,B.log_point hv'] using hC
    · have hStart : γ 0 ∈ B.inside := by
        rw [h0,← B.point_zero]
        exact B.point_mem_inside (Metric.mem_ball_self B.radius_pos)
      have hOut : ∃ t ∈ Icc (0:ℝ) 1, γ t ∉ B.inside := by
        by_contra h
        apply hI
        intro t ht
        by_contra hbt
        exact h ⟨t,ht,hbt⟩
      obtain ⟨t,ht,ho,hCl⟩ := exists_first_exit_closed_prefix B.inside_open hγ.continuousOn_interval hStart hOut
      have hC : MapsTo γ (Icc (0:ℝ) t) B.closedImage := 
        fun _ hs => B.closure_inside_subset_closed (hCl hs)
      have hb := B.boundary_log_bound (hC (show t ∈ Icc (0:ℝ) t from ⟨ht.1.le,le_rfl⟩)) ho
      have hL := B.closed_piecewise_length_bound γ (hγ.restrict le_rfl ht.2 ht.1.le) hC
      rw [hLog0,anchorRadialNorm_zero,ENNReal.ofReal_zero,zero_add] at hL
      exact (ENNReal.ofReal_le_ofReal (hδ.trans hb)).trans
        (hL.trans (intrinsicELength_mono G γ le_rfl ht.2))

#print axioms OriginalPiecewiseC1.continuousOn_interval
#print axioms ActualBasedNormalBall.closed_piecewise_length_bound
#print axioms ActualBasedNormalBall.short_radial_is_actual_distance
end CannasHarness.Smooth.Ch06RiemannianCoordinates
