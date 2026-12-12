import CannasHarness.Chapter19NativeChartAction
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Interval
namespace CannasHarness.Variation.Ch19ActualEndpointChartWindows
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "I" => 𝓘(ℝ, E)
local notation "R" => 𝓘(ℝ, ℝ)

/-- Actual atlas-chart and compact convex coordinate-ball control for
TWO native curves on a real closed time window. These data are later
CONSTRUCTED from endpoint equality and genuine smoothness. -/
structure ChartWindow (γ η : ℝ → M) (p : M) (u v : ℝ) where
  lt : u < v
  radius : ℝ
  radius_pos : 0 < radius
  closedBall_subset : Metric.closedBall ((chartAt E p) p) radius ⊆ (chartAt E p).target
  gamma_source : MapsTo γ (Icc u v) (chartAt E p).source
  eta_source : MapsTo η (Icc u v) (chartAt E p).source
  gamma_ball : MapsTo ((chartAt E p) ∘ γ) (Icc u v) (Metric.closedBall ((chartAt E p) p) radius)
  eta_ball : MapsTo ((chartAt E p) ∘ η) (Icc u v) (Metric.closedBall ((chartAt E p) p) radius)
  gamma_smooth : ContDiffOn ℝ ∞ ((chartAt E p) ∘ γ) (Icc u v)
  eta_smooth : ContDiffOn ℝ ∞ ((chartAt E p) ∘ η) (Icc u v)

omit [IsManifold 𝓘(ℝ, E) ∞ M] [NormedSpace ℝ E] in
/-- TWO curves sharing a point genuinely stay in a common original
atlas chart and a closed convex coordinate ball near that time.
No chart, chart-containment or smooth-coordinate witness is supplied. -/
theorem exists_common_native_chart_control (γ η : ℝ → M) (S : Set ℝ) (t₀ : ℝ)
    (hγ : ContinuousWithinAt γ S t₀) (hη : ContinuousWithinAt η S t₀) (heq : η t₀ = γ t₀) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ r : ℝ, 0 < r ∧
      Metric.closedBall ((chartAt E (γ t₀)) (γ t₀)) r ⊆ (chartAt E (γ t₀)).target ∧
      ∀ t ∈ S, dist t t₀ < σ →
        γ t ∈ (chartAt E (γ t₀)).source ∧ η t ∈ (chartAt E (γ t₀)).source ∧
        (chartAt E (γ t₀)) (γ t) ∈ Metric.closedBall ((chartAt E (γ t₀)) (γ t₀)) r ∧
        (chartAt E (γ t₀)) (η t) ∈ Metric.closedBall ((chartAt E (γ t₀)) (γ t₀)) r := by
  let p := γ t₀
  let e := chartAt E p
  have hps : p ∈ e.source := mem_chart_source E p
  have hpt : e p ∈ e.target := e.map_source hps
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp e.open_target (e p) hpt
  let r := r₀ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hclosed : Metric.closedBall (e p) r ⊆ e.target := by
    intro x hx
    apply hball
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hx
    dsimp [r] at hx
    linarith
  let U := e.source ∩ e ⁻¹' Metric.ball (e p) r
  have hU : U ∈ 𝓝 p := inter_mem (e.open_source.mem_nhds hps)
    ((e.continuousAt hps).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))
  have hg : ∀ᶠ t in 𝓝[S] t₀, γ t ∈ U := hγ hU
  have he : ∀ᶠ t in 𝓝[S] t₀, η t ∈ U := hη (by rw [heq]; exact hU)
  obtain ⟨σ, hσ, hall⟩ := Metric.mem_nhdsWithin_iff.mp (hg.and he)
  refine ⟨σ, hσ, r, hr, hclosed, ?_⟩
  intro t ht hdist
  have h := hall ⟨hdist, ht⟩
  exact ⟨h.1.1, h.2.1, Metric.ball_subset_closedBall h.1.2, Metric.ball_subset_closedBall h.2.2⟩

private def chartWindow_from_control
    (γ η : ℝ → M) (c d t₀ σ r u v : ℝ) (huv : u < v)
    (hγ : ContMDiffOn R I ∞ γ (Icc c d)) (hη : ContMDiffOn R I ∞ η (Icc c d))
    (hr : 0 < r)
    (hclosed : Metric.closedBall ((chartAt E (γ t₀)) (γ t₀)) r ⊆ (chartAt E (γ t₀)).target)
    (hall : ∀ t ∈ Icc c d, dist t t₀ < σ →
        γ t ∈ (chartAt E (γ t₀)).source ∧ η t ∈ (chartAt E (γ t₀)).source ∧
        (chartAt E (γ t₀)) (γ t) ∈ Metric.closedBall ((chartAt E (γ t₀)) (γ t₀)) r ∧
        (chartAt E (γ t₀)) (η t) ∈ Metric.closedBall ((chartAt E (γ t₀)) (γ t₀)) r)
    (hsub : Icc u v ⊆ Icc c d) (hnear : ∀ t ∈ Icc u v, dist t t₀ < σ) :
    ChartWindow (E := E) γ η (γ t₀) u v := by
  let p := γ t₀
  have hg : MapsTo γ (Icc u v) (chartAt E p).source := fun t ht => (hall t (hsub ht) (hnear t ht)).1
  have he : MapsTo η (Icc u v) (chartAt E p).source := fun t ht => (hall t (hsub ht) (hnear t ht)).2.1
  exact {
    lt := huv
    radius := r
    radius_pos := hr
    closedBall_subset := hclosed
    gamma_source := hg
    eta_source := he
    gamma_ball := fun t ht => (hall t (hsub ht) (hnear t ht)).2.2.1
    eta_ball := fun t ht => (hall t (hsub ht) (hnear t ht)).2.2.2
    gamma_smooth := contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_chart («I» := I) (n := ∞) (x := p)).comp (hγ.mono hsub) hg)
    eta_smooth := contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_chart («I» := I) (n := ∞) (x := p)).comp (hη.mono hsub) he) }

/-- Actual LEFT endpoint window, with positive width strictly less than
one quarter of the original subinterval, DERIVED from original smooth
curves sharing that endpoint. -/
theorem exists_actual_left_chart_window (γ η : ℝ → M) (c d : ℝ) (hcd : c < d)
    (hγ : ContMDiffOn R I ∞ γ (Icc c d)) (hη : ContMDiffOn R I ∞ η (Icc c d)) (heq : η c = γ c) :
    ∃ δ : ℝ, 0 < δ ∧ 4 * δ < d - c ∧ Nonempty (ChartWindow (E := E) γ η (γ c) c (c + δ)) := by
  obtain ⟨σ, hσ, r, hr, hclosed, hall⟩ := exists_common_native_chart_control (E := E) γ η (Icc c d) c
    (hγ c (left_mem_Icc.mpr hcd.le)).continuousWithinAt
    (hη c (left_mem_Icc.mpr hcd.le)).continuousWithinAt heq
  let δ := min (σ / 2) ((d - c) / 8)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδσ : δ ≤ σ / 2 := min_le_left _ _
  have hδd : δ ≤ (d - c) / 8 := min_le_right _ _
  refine ⟨δ, hδ, by nlinarith, ⟨chartWindow_from_control (E := E) γ η c d c σ r c (c + δ)
    (by linarith) hγ hη hr hclosed hall ?_ ?_⟩⟩
  · exact Icc_subset_Icc le_rfl (by linarith)
  · intro t ht
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2]

/-- Actual RIGHT endpoint window, independently on the original time
coordinate, with no change to the native physical time or velocity. -/
theorem exists_actual_right_chart_window (γ η : ℝ → M) (c d : ℝ) (hcd : c < d)
    (hγ : ContMDiffOn R I ∞ γ (Icc c d)) (hη : ContMDiffOn R I ∞ η (Icc c d)) (heq : η d = γ d) :
    ∃ δ : ℝ, 0 < δ ∧ 4 * δ < d - c ∧ Nonempty (ChartWindow (E := E) γ η (γ d) (d - δ) d) := by
  obtain ⟨σ, hσ, r, hr, hclosed, hall⟩ := exists_common_native_chart_control (E := E) γ η (Icc c d) d
    (hγ d (right_mem_Icc.mpr hcd.le)).continuousWithinAt
    (hη d (right_mem_Icc.mpr hcd.le)).continuousWithinAt heq
  let δ := min (σ / 2) ((d - c) / 8)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδσ : δ ≤ σ / 2 := min_le_left _ _
  have hδd : δ ≤ (d - c) / 8 := min_le_right _ _
  refine ⟨δ, hδ, by nlinarith, ⟨chartWindow_from_control (E := E) γ η c d d σ r (d - δ) d
    (by linarith) hγ hη hr hclosed hall ?_ ?_⟩⟩
  · exact Icc_subset_Icc (by linarith) le_rfl
  · intro t ht
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith [ht.1]

#print axioms exists_common_native_chart_control
#print axioms exists_actual_left_chart_window
#print axioms exists_actual_right_chart_window
end CannasHarness.Variation.Ch19ActualEndpointChartWindows
