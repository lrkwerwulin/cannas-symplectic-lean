import CannasHarness.Chapter06RiemannianShortGeodesicUniqueness

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal
open CannasHarness.Smooth CannasHarness.Smooth.Ch06RiemannianCoordinates
namespace CannasAudit.Ch06IntrinsicDistance

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

theorem original_metric_distance_germ (G : SmoothRiemannianMetric E M) (p : M) :
    ∃ (A : ActualChartSprayGerm G p) (B : ActualNormalBall G p A),
      ∀ v ∈ Metric.ball (0:E) B.radius, radialNorm G p v < B.barrier →
        sInf {l | ∃ γ : ℝ → M, OriginalPiecewiseC1 (E := E) γ 0 1 ∧
          γ 0 = p ∧ γ 1 = B.point v ∧ l = intrinsicELength G γ 0 1} =
          ENNReal.ofReal (radialNorm G p v) :=
  actual_normal_edist G p

theorem escape_requires_positive_length (G : SmoothRiemannianMetric E M) (p : M)
    (A : ActualChartSprayGerm G p) (B : ActualNormalBall G p A) (γ : ℝ → M)
    (hγ : OriginalPiecewiseC1 (E := E) γ 0 1) (h0 : γ 0 = p)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hOut : γ t ∉ B.inside) :
    ENNReal.ofReal B.barrier ≤ ∫⁻ u in Icc (0:ℝ) 1, ENNReal.ofReal (intrinsicSpeed G γ u) :=
  B.escape_length_lower γ hγ h0 ht hOut

theorem literal_constant_speed_uniqueness (G : SmoothRiemannianMetric E M) (p : M)
    (A : ActualChartSprayGerm G p) (B : ActualNormalBall G p A) (v : E)
    (hv : v ∈ Metric.ball (0:E) B.radius) (hShort : radialNorm G p v < B.barrier)
    (γ : ℝ → M) (hγ : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 γ (Icc (0:ℝ) 1))
    (h0 : γ 0 = p) (h1 : γ 1 = B.point v)
    (hC : ∃ r : ℝ, ∀ t ∈ Ioo (0:ℝ) 1, intrinsicSpeed G γ t = r)
    (hM : intrinsicELength G γ 0 1 = originalPiecewiseEDist G p (B.point v)) :
    ∀ t ∈ Icc (0:ℝ) 1, γ t =
      (extChartAt 𝓘(ℝ,E) p).symm (A.position (t,(extChartAt 𝓘(ℝ,E) p p,v))) :=
  fun _ ht => B.unique_constant_speed_minimizer γ hv hShort hγ h0 h1 hC hM ht

#print axioms original_metric_distance_germ
#print axioms escape_requires_positive_length
#print axioms literal_constant_speed_uniqueness
end CannasAudit.Ch06IntrinsicDistance
