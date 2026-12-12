import CannasHarness.Chapter06RiemannianBasedNearestVariation
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold ENNReal
open CannasHarness.Smooth CannasHarness.Smooth.Ch06RiemannianCoordinates
namespace CannasAudit.Ch06VaryingBase
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)

theorem all_path_distance_uniform_at_nearby_bases (G : SmoothRiemannianMetric E M) (p : M)
    (A : ActualChartSprayGerm G p) :
    ∃ (W : Set E) (r δ : ℝ), IsOpen W ∧ extChartAt IE p p ∈ W ∧ 0 < r ∧ 0 < δ ∧
      ∀ q ∈ W, ∃ B : ActualBasedNormalBall G p A q, B.radius = r ∧ B.barrier = δ ∧
        ∀ v ∈ Metric.ball (0:E) r, anchorRadialNorm G p q v < δ →
          originalPiecewiseEDist G ((extChartAt IE p).symm q) (B.point v) =
            ENNReal.ofReal (anchorRadialNorm G p q v) := by
  obtain ⟨W,r,δ,hW,hWp,hr,hδ,hB⟩ := exists_uniform_actual_based_normal_balls G p A
  refine ⟨W,r,δ,hW,hWp,hr,hδ,?_⟩
  intro q hq
  obtain ⟨B,hBr,hBd⟩ := hB q hq
  exact ⟨B,hBr,hBd,fun v hv hsmall => B.short_radial_is_actual_distance
    (hBr.symm ▸ hv) (hBd.symm ▸ hsmall.le)⟩

theorem arbitrary_true_moving_base_nearest_orthogonality {G : SmoothRiemannianMetric E M}
    {p : M} {A : ActualChartSprayGerm G p} {q : E} (B : ActualBasedNormalBall G p A q)
    {v : E} (hv : v ∈ Metric.ball (0 : E) B.radius)
    (hδ : anchorRadialNorm G p q v ≤ B.barrier) {β : ℝ → E} {u : E}
    (hβ : HasDerivAt β u 0) (hβ0 : β 0 = q)
    (hN : ∀ᶠ t in 𝓝 (0 : ℝ), originalPiecewiseEDist G ((extChartAt IE p).symm q) (B.point v) ≤
      originalPiecewiseEDist G ((extChartAt IE p).symm (β t)) (B.point v)) :
    chartGram G p q v u = 0 :=
  B.orthogonal_to_actual_base_curve hv hδ hβ hβ0 hN

#print axioms all_path_distance_uniform_at_nearby_bases
#print axioms arbitrary_true_moving_base_nearest_orthogonality
end CannasAudit.Ch06VaryingBase
