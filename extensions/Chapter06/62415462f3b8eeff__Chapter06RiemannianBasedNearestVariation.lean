import CannasHarness.Chapter06RiemannianBasedRadialDistance

/-! Actual orthogonality at a varying nearby base, for every genuine
differentiable variation through candidate nearest points. The varied
shootings need only be competitors, not minimizing geodesics. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
variable {G : SmoothRiemannianMetric E M} {p : M} {A : ActualChartSprayGerm G p} {q : E}
variable (B : ActualBasedNormalBall G p A q)

theorem ActualBasedNormalBall.orthogonal_to_actual_base_curve {v : E}
    (hv : v ∈ Metric.ball (0:E) B.radius) (hδ : anchorRadialNorm G p q v ≤ B.barrier)
    {β : ℝ → E} {u : E} (hβ : HasDerivAt β u 0) (hβ0 : β 0 = q)
    (hNearest : ∀ᶠ t in 𝓝 (0:ℝ),
      originalPiecewiseEDist G ((extChartAt IE p).symm q) (B.point v) ≤
      originalPiecewiseEDist G ((extChartAt IE p).symm (β t)) (B.point v)) :
    chartGram G p q v u = 0 := by
  let c := extChartAt IE p
  let g := chartGram G p
  let z : E × E := (q,v)
  obtain ⟨Z,hZ0,hZ,hEnergy⟩ := B.actual_fixed_end_variation v (Metric.ball_subset_closedBall hv) β u hβ hβ0
  have hPt : c.symm (A.exp z) = B.point v :=
    congrArg c.symm (congrFun B.apply_eq v).symm
  have hd := B.short_radial_is_actual_distance hv hδ
  have hLocal : IsLocalMin (phaseEnergy g ∘ Z) (0:ℝ) := by
    change ∀ᶠ t in 𝓝 (0:ℝ), phaseEnergy g (Z 0) ≤ phaseEnergy g (Z t)
    filter_upwards [hNearest,hZ] with s hNs hZs
    obtain ⟨hsU,hsB,hsEnd⟩ := hZs
    have hGeom := actual_geodesic_competitor_distance_le A hsU
    change originalPiecewiseEDist G (c.symm (Z s).1) (c.symm (A.exp (Z s))) ≤ _ at hGeom
    rw [hsB,hsEnd,hPt] at hGeom
    rw [hd] at hNs
    have hR := (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).1 (hNs.trans hGeom)
    have hT : (Z s).1 ∈ c.target := by
      have h0 : (0:ℝ) ∈ Ioo (-2:ℝ) 2 := by constructor <;> norm_num
      simpa only [A.unitPhase_initial hsU] using A.unitPhase_stays hsU h0
    have hA : 0 ≤ phaseEnergy g (Z s) := chartGram_nonneg (actual_chart_metric G p) hT (Z s).2
    have hAz : 0 ≤ phaseEnergy g z := chartGram_nonneg (actual_chart_metric G p) B.base_target v
    have h0sq : (anchorRadialNorm G p q v)^2 = phaseEnergy g z := Real.sq_sqrt hAz
    have h1sq : (Real.sqrt (phaseEnergy g (Z s)))^2 = phaseEnergy g (Z s) := Real.sq_sqrt hA
    have hPos := mul_nonneg (sub_nonneg.mpr hR)
      (add_nonneg (Real.sqrt_nonneg (phaseEnergy g (Z s))) (anchorRadialNorm_nonneg G p q v))
    rw [hZ0]
    nlinarith
  have hZero := hLocal.hasDerivAt_eq_zero hEnergy
  change -2 * g q v u = 0 at hZero
  change g q v u = 0
  linarith

#print axioms ActualBasedNormalBall.orthogonal_to_actual_base_curve
end CannasHarness.Smooth.Ch06RiemannianCoordinates
