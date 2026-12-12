import CannasHarness.Chapter06RiemannianCompactNativeExp

/-! The compactly glued exponential agrees with every centered
actual chart branch in a neighborhood of its own particular zero.
The chosen finite atlas does not modify the original geodesic. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle IE M

theorem CompactNativeExponential.agrees_with_centered_branch
    {G : SmoothRiemannianMetric E M} {K : Set M}
    (g : CompactNativeExponential G K) {p : M} (hp : p ∈ K) (A : ActualChartSprayGerm G p) :
    g.toFun =ᶠ[𝓝 (tangentZero p : TM)] nativeExpPatch A := by
  obtain ⟨q,B,hB,hF⟩ := g.agrees_with_actual_local_branch (tangentZero p) (g.includes_zero hp)
  obtain ⟨V,hVo,hVp,_,hEq⟩ :=
    nativeExpPatch_agreement_near_zero G q p p B A hB (nativeExpPatchDomain_zero_center A)
  exact hF.trans (Filter.mem_of_superset (hVo.mem_nhds hVp) hEq)

#print axioms CompactNativeExponential.agrees_with_centered_branch
end CannasHarness.Smooth.Ch06RiemannianCoordinates
