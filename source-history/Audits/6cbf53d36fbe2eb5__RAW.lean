import CannasHarness.Chapter06RiemannianCompactNativeExp
import CannasHarness.Chapter06RiemannianCompactMetricDisk
import CannasHarness.Chapter06RiemannianCompactBranchInjectivity
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold
open CannasHarness.Smooth CannasHarness.Smooth.Ch06RiemannianCoordinates
namespace CannasAudit.Ch06CompactExponential
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => (ModelWithCorners.prod (𝓘(ℝ,E)) (𝓘(ℝ,E)))
local notation "TM" => TangentBundle IE M

theorem actual_compact_branch_glued (G : SmoothRiemannianMetric E M) (K : Set M) (hK : IsCompact K) :
    ∃ (U : Set TM) (f : TM → M), IsOpen U ∧ MapsTo tangentZero K U ∧
      ContMDiffOn IT IE ∞ f U ∧ (∀ x ∈ K, f (tangentZero x) = x) ∧
      ∀ z ∈ U, ∃ (p : M) (A : ActualChartSprayGerm G p),
        z ∈ nativeExpPatchDomain A ∧ f =ᶠ[𝓝 z] nativeExpPatch A := by
  obtain ⟨A⟩ := exists_compact_native_exponential G K hK
  exact ⟨A.domain,A.toFun,A.domain_open,A.includes_zero,A.smooth,A.zero_identity,A.agrees_with_actual_local_branch⟩

theorem actual_metric_uniform_disk (G : SmoothRiemannianMetric E M) (K : Set M) (hK : IsCompact K)
    (U : Set TM) (hU : IsOpen U) (hKU : MapsTo tangentZero K U) :
    ∃ r > 0, ∀ z : TM, z.proj ∈ K → (G.metric z.proj).bilinear z.snd z.snd < r → z ∈ U :=
  original_metricDisk_near_compact G hK hU hKU

#print axioms actual_compact_branch_glued
#print axioms actual_metric_uniform_disk
end CannasAudit.Ch06CompactExponential
