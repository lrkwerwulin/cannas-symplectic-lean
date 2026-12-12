import CannasHarness.Chapter06RiemannianShortGeodesicUniqueness

/-! Small balls for the actual piecewise-C¹ path distance are genuine
manifold-open neighborhoods and form a local neighborhood basis.
No metric topology or completeness of the ambient manifold is assumed. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)

omit [T2Space M] in
theorem radialNorm_smul (G : SmoothRiemannianMetric E M) (p : M) (a : ℝ) (v : E) :
    radialNorm G p (a • v) = |a| * radialNorm G p v := by
  let g := chartGram G p (extChartAt IE p p)
  have h : g (a • v) (a • v) = a^2 * g v v := by
    simp only [map_smul,smul_apply,smul_eq_mul]
    ring
  change Real.sqrt (g (a • v) (a • v)) = |a| * Real.sqrt (g v v)
  rw [h,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq_eq_abs]

/-- In the finite-dimensional original coordinate model, sufficiently
small true radial norm implies a small ordinary coordinate norm. -/
theorem exists_radial_threshold (G : SmoothRiemannianMetric E M) (p : M) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ v : E, radialNorm G p v < δ → v ∈ Metric.ball (0:E) r := by
  obtain ⟨δ,hδ,hS⟩ := exists_radial_sphere_barrier G p hr
  refine ⟨δ,hδ,?_⟩
  intro v hv
  by_contra h
  have hrv : r ≤ ‖v‖ := le_of_not_gt (fun hv' => h (mem_ball_zero_iff.mpr hv'))
  have hV : 0 < ‖v‖ := hr.trans_le hrv
  let k := r / ‖v‖
  have hk : 0 ≤ k := div_nonneg hr.le hV.le
  have hk1 : k ≤ 1 := (div_le_one hV).2 hrv
  have hVk : k • v ∈ Metric.sphere (0:E) r := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg hk]
    exact div_mul_cancel₀ r hV.ne'
  have hB := hS (k • v) hVk
  rw [radialNorm_smul,abs_of_nonneg hk] at hB
  exact hv.not_ge (hB.trans (mul_le_of_le_one_left (radialNorm_nonneg G p v) hk1))

variable {G : SmoothRiemannianMetric E M} {p : M} {A : ActualChartSprayGerm G p}
variable (B : ActualNormalBall G p A)

theorem ActualNormalBall.small_distance_ball_image {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ B.barrier) :
    {y : M | originalPiecewiseEDist G p y < ENNReal.ofReal ε} =
      B.point '' (Metric.ball (0:E) B.radius ∩ radialNorm G p ⁻¹' Iio ε) := by
  ext y
  constructor
  · intro hy
    have hC := (ENNReal.ofReal_lt_ofReal_iff hε).1 ((B.clipped_lower_edist y).trans_lt hy)
    have hI : y ∈ B.inside := by
      by_contra hOut
      classical
      simp only [ActualNormalBall.clippedRadius,if_neg hOut] at hC
      exact hC.not_ge hε'
    have hRad : radialNorm G p (B.log y) < ε := by
      classical
      simp only [ActualNormalBall.clippedRadius,if_pos hI] at hC
      exact (min_lt_iff.mp hC).resolve_right (not_lt_of_ge hε')
    obtain ⟨v,hv,hvEq⟩ := hI.2
    have hv' := Metric.ball_subset_closedBall hv
    have hP : B.point v = y := by
      change (extChartAt IE p).symm (B.e v) = y
      rw [hvEq]
      exact (extChartAt IE p).left_inv hI.1
    refine ⟨v,⟨hv,?_⟩,hP⟩
    change radialNorm G p v < ε
    simpa only [← hP,B.log_point hv'] using hRad
  · rintro ⟨v,⟨hv,hvε⟩,rfl⟩
    have hv' : radialNorm G p v < ε := hvε
    change originalPiecewiseEDist G p (B.point v) < ENNReal.ofReal ε
    rw [B.radial_edist_eq hv (hv'.le.trans hε')]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).2 hv'

theorem ActualNormalBall.small_distance_ball_open {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ B.barrier) :
    IsOpen {y : M | originalPiecewiseEDist G p y < ENNReal.ofReal ε} := by
  rw [B.small_distance_ball_image hε hε']
  let c := extChartAt IE p
  let V := Metric.ball (0:E) B.radius ∩ radialNorm G p ⁻¹' Iio ε
  have hO : IsOpen V := Metric.isOpen_ball.inter (isOpen_Iio.preimage (radialNorm_continuous G p))
  have hSub : V ⊆ B.e.source := fun _ hv => B.closed_source (Metric.ball_subset_closedBall hv.1)
  have hEq : B.point '' V = c.source ∩ c ⁻¹' (B.e '' V) := by
    ext y
    constructor
    · rintro ⟨v,hv,rfl⟩
      have he := B.exp_maps_target (Metric.ball_subset_closedBall hv.1)
      exact ⟨c.map_target he,⟨v,hv,(c.right_inv he).symm⟩⟩
    · intro hy
      obtain ⟨v,hv,he⟩ := hy.2
      refine ⟨v,hv,?_⟩
      change c.symm (B.e v) = y
      rw [he,c.left_inv hy.1]
  change IsOpen (B.point '' V)
  rw [hEq]
  exact (continuousOn_extChartAt (I := IE) p).isOpen_inter_preimage (isOpen_extChartAt_source p)
    (B.e.isOpen_image_of_subset_source hO hSub)

/-- The original path distance small balls refine every original
manifold neighborhood of their center. -/
theorem ActualNormalBall.small_distance_ball_refines {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ ε > 0, ε ≤ B.barrier ∧
      {y : M | originalPiecewiseEDist G p y < ENNReal.ofReal ε} ⊆ U := by
  have hPc : ContinuousOn B.point (Metric.closedBall (0:E) B.radius) :=
    (continuousOn_extChartAt_symm (I := IE) p).comp
      (B.e.continuousOn.mono B.closed_source) (fun _ hv => B.exp_maps_target hv)
  have hP : ContinuousAt B.point (0:E) :=
    hPc.continuousAt (Metric.closedBall_mem_nhds _ B.radius_pos)
  have hN : B.point ⁻¹' U ∈ 𝓝 (0:E) :=
    hP.preimage_mem_nhds (B.point_zero.symm ▸ hU)
  obtain ⟨r,hr,hSub⟩ := Metric.mem_nhds_iff.mp hN
  obtain ⟨δ,hδ,hR⟩ := exists_radial_threshold G p hr
  let ε := min δ B.barrier
  have hε : 0 < ε := lt_min hδ B.barrier_pos
  have hεB : ε ≤ B.barrier := min_le_right _ _
  refine ⟨ε,hε,hεB,?_⟩
  rw [B.small_distance_ball_image hε hεB]
  rintro _ ⟨v,⟨_,hv⟩,rfl⟩
  exact hSub (hR v ((show radialNorm G p v < ε from hv).trans_le (min_le_left _ _)))

#print axioms exists_radial_threshold
#print axioms ActualNormalBall.small_distance_ball_image
#print axioms ActualNormalBall.small_distance_ball_open
#print axioms ActualNormalBall.small_distance_ball_refines
end CannasHarness.Smooth.Ch06RiemannianCoordinates
