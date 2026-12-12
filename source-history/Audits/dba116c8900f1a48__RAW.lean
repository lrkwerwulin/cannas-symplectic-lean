import CannasHarness.Chapter06RiemannianSmoothNormalEmbedding
import CannasHarness.Chapter06RiemannianNormalPhaseDerivative
import CannasHarness.Chapter06RiemannianNormalTotalChart
import CannasHarness.Chapter06RiemannianSmoothLocalIFT
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold
open CannasHarness.Smooth CannasHarness.Ch06NormalQuotient CannasHarness.Smooth.Ch06RiemannianCoordinates
namespace CannasAudit.Ch06ActualMetricNormal
variable {E F X M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℝ,F) ∞ X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)
local notation "Q" => QuotientModel E F

omit [IsManifold 𝓘(ℝ,F) ∞ X] [T2Space M] in
theorem actual_quotient_has_the_unique_metric_normal_vector
    {i : X → M} (h : NativeImmersion (F := F) (E := E) i) (G : SmoothRiemannianMetric E M)
    (x : X) (a : ActualNormalFiber (F := F) (E := E) i x) :
    ∃! v : TangentSpace IE (i x),
      (Submodule.Quotient.mk v : ActualNormalFiber (F := F) (E := E) i x) = a ∧
      ∀ u : TangentSpace IF x, (G.metric (i x)).bilinear v (mfderiv IF IE i x u) = 0 := by
  refine ⟨nativeMetricNormalLift h G x a,⟨(nativeMetricNormalLift_correct h G x a).2,
    (nativeMetricNormalLift_correct h G x a).1⟩,?_⟩
  intro v hv
  exact nativeMetricNormalLift_unique h G x a v hv.2 hv.1

theorem normal_shooting_native_model_is_invertible_at_zero
    {i : X → M} (h : NativeImmersion (F := F) (E := E) i) (G : SmoothRiemannianMetric E M)
    (x : X) (A : ActualChartSprayGerm G (i x)) :
    (fderiv ℝ (A.exp ∘ normalPhaseModel h G x) ((extChartAt IF x) x, (0:Q))).IsInvertible :=
  normalExpModel_at_zero_invertible h G x A

#print axioms actual_quotient_has_the_unique_metric_normal_vector
#print axioms normal_shooting_native_model_is_invertible_at_zero
end CannasAudit.Ch06ActualMetricNormal
