import CannasHarness.Chapter09CompactNativeTangentTests
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NativeTangentEntourageEstimate
open Ch09FiniteNativeChartBalls Ch09CompactNativeTangentTests Ch09CompactEntourageControl
variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "TN" => TangentBundle IE N

/-- A TRUE tangent entourage on the actual compact native unit-test set
forces both actual chart-image membership and a genuine operator-norm
bound on the ACTUAL coordinate derivative. Neither bound is supplied.
Zero test vectors enforce chart membership, unit vectors enforce norm. -/
theorem tangent_entourage_coordinate_estimate (d : BallData (E := E) (N := N))
    (ut : UniformSpace TN) (hut : ut.toTopologicalSpace = (inferInstance : TopologicalSpace TN)) :
    ∃ W ∈ ut.uniformity, ∀ f : N → N, ContMDiff IE IE ∞ f →
      (∀ q ∈ testSet d, (tangentMap IE IE f q,q) ∈ W) →
      (∀ x ∈ coordinateDomain d,
        f ((chartAt E d.center).symm x) ∈ (chartAt E d.center).source) ∧
      ∀ x ∈ coordinateDomain d,
        ‖fderiv ℝ (coordinateMap d f) x - ContinuousLinearMap.id ℝ E‖ ≤ (1/2 : ℝ) := by
  let O : Set TN := {q | q.proj ∈ (chartAt E d.center).source}
  have hO : IsOpen O := (chartAt E d.center).open_source.preimage
    (FiberBundle.continuous_proj E (TangentSpace IE))
  let B : Set (E × E) := {z | dist z.1 z.2 < (1/2 : ℝ)}
  have hB : B ∈ (inferInstance : UniformSpace E).uniformity := Metric.dist_mem_uniformity (by norm_num)
  obtain ⟨W,hW,hWC⟩ := compact_map_entourage_compatible ut hut (inferInstance : UniformSpace E) rfl
    (tangentCoordinate d) O hO (tangentCoordinate_continuousOn d)
    (testSet d) (testSet_compact d) (testSet_in_chart d) B hB
  refine ⟨W,hW,?_⟩
  intro f hf hNear
  have hImage : ∀ x ∈ coordinateDomain d,
      f ((chartAt E d.center).symm x) ∈ (chartAt E d.center).source := by
    intro x hx
    have hz : (x,0) ∈ parameterSet d := ⟨Metric.ball_subset_closedBall hx,by simp⟩
    have hq : testMap d (x,0) ∈ testSet d := mem_image_of_mem _ hz
    have h := (hWC (testMap d (x,0)) hq (tangentMap IE IE f (testMap d (x,0))) (hNear _ hq)).1
    change f ((testMap d (x,0)).proj) ∈ (chartAt E d.center).source at h
    rw [testMap_base d (x,0) (coordinateDomain_subset d hx)] at h
    exact h
  refine ⟨hImage,?_⟩
  intro x hx
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num)
  intro v hv
  have hz : (x,v) ∈ parameterSet d := by
    refine ⟨Metric.ball_subset_closedBall hx,?_⟩
    change dist v (0:E) ≤ 1
    simpa only [dist_zero_right,hv] using (le_refl (1:ℝ))
  have hq : testMap d (x,v) ∈ testSet d := mem_image_of_mem _ hz
  have h := (hWC (testMap d (x,v)) hq (tangentMap IE IE f (testMap d (x,v))) (hNear _ hq)).2
  change dist (tangentCoordinate d (tangentMap IE IE f (testMap d (x,v))))
    (tangentCoordinate d (testMap d (x,v))) < (1/2 : ℝ) at h
  rw [testMap_coordinate d (x,v) (coordinateDomain_subset d hx)] at h
  rw [← coordinate_derivative_test d f hf hImage x hx v] at h
  simpa only [sub_apply,ContinuousLinearMap.id_apply,dist_eq_norm] using h.le

#print axioms tangent_entourage_coordinate_estimate
end CannasHarness.Smooth.Ch09NativeTangentEntourageEstimate
