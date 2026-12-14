import CannasHarness.Chapter11ActualS3BishopRadialBarrierRegularLimit

/-! The actual native characteristic singularity at the center is not
a limit of this particular late family under the exact prior radial
barrier hypothesis. There is no general exclusion of boundary bubbles. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000
noncomputable section
open Set Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology
open CannasHarness.Ch11ActualRadialBishopBarrier
open CannasHarness.Smooth.Ch11ActualS3Stereo
  CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
  CannasHarness.Smooth.Ch11ActualS3NativeTangent
  CannasHarness.Smooth.Ch11OriginalVolumeContraction

@[reducible] local instance instRawActualS3RadialBishopBarrierChartedSpace :
    ChartedSpace X S3 := actualS3TwoChartedSpace

theorem raw_actual_bishop_previous_radial_boundary_produces_uniform_distance
    {I : Type*} [TopologicalSpace I] [PreconnectedSpace I]
    (D : ActualS3EarlierRadialBishopData I) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ dist (D.surface (D.late_trace i : ActualSurfaceCoord)) (D.surface 0) :=
  actual_s3_bishop_earlier_radial_boundary_gives_uniform_ambient_separation D

theorem raw_actual_bishop_previous_radial_boundary_excludes_original_singular_limit
    {I : Type*} [TopologicalSpace I] [PreconnectedSpace I]
    (D : ActualS3EarlierRadialBishopData I)
    (α : NativeCotangentField) (s : ℝ) (hs : s^2 = 1)
    (hDer : ∀ x ∈ D.filling, MDifferentiableAt (𝓘(ℝ,ActualSurfaceCoord)) (𝓘(ℝ,X)) D.surface x)
    (hChart : MapsTo D.surface D.filling (actualStereo s hs).source)
    (hCenter : actualS3CharacteristicSurfaceCovector α D.surface s hs 0 = 0)
    (hUnique : ∀ x ∈ D.filling, actualS3CharacteristicSurfaceCovector α D.surface s hs x = 0 → x = 0)
    {A : Type*} {l : Filter A} [NeBot l] (a : A → I) {p : S3}
    (hLim : Tendsto (fun i => D.surface (D.late_trace (a i) : ActualSurfaceCoord)) l (𝓝 p)) :
    p ≠ D.surface 0 ∧
    ∃ x ∈ D.filling, D.surface x = p ∧
      ((α (D.surface x)).comp (actualS3CharacteristicSurfaceDerivative D.surface x)) ≠ 0 := by
  have h := actual_s3_bishop_radial_barrier_late_limit_is_characteristically_regular
    D α s hs hDer hChart hCenter hUnique a hLim
  obtain ⟨x,hx,he,_,hn,_⟩ := h.2.2
  exact ⟨h.1,x,hx,he,hn⟩

#print axioms raw_actual_bishop_previous_radial_boundary_produces_uniform_distance
#print axioms raw_actual_bishop_previous_radial_boundary_excludes_original_singular_limit
