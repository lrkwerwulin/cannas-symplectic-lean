import CannasHarness.Chapter11ActualS3NativeCharacteristicLinearizationLink

/-! Independent literal endpoint and fixed-window checks for the
same characteristic generator in the same actual surface chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4900000

noncomputable section
namespace ActualCannasCh11P66NativeCharacteristicLinearizationLinkRAW
open CannasHarness.Smooth
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3NativeTangent
open Set unitInterval
open scoped Topology Manifold ContDiff

local instance ch11CharacteristicLinearizationRAW_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11CharacteristicLinearizationRAW_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic
local notation "I₂" => 𝓘(ℝ, Fin 2 → ℝ)
local notation "I₃" => 𝓘(ℝ, X)

theorem literal_original_characteristic_convex_blend_has_uniform_linear_lower_bound
    (α : NativeCotangentField) (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    {ι : (Fin 2 → ℝ) → S3} {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    (hι : ContMDiffOn I₂ I₃ ∞ ι U) (s : ℝ) (hs : s^2 = 1)
    (hChart : MapsTo ι U (actualStereo s hs).source) {x : Fin 2 → ℝ} (hx : x ∈ U)
    (h0 : actualS3CharacteristicSurfaceGenerator α ι s hs x = 0)
    (hD : (fderiv ℝ (actualS3CharacteristicSurfaceGenerator α ι s hs) x).det ≠ 0) :
    let W := actualS3CharacteristicSurfaceGenerator α ι s hs
    let A := fderiv ℝ W x
    ∃ R : ℝ, 0 < R ∧ ∀ h : Fin 2 → ℝ, ‖h‖ ≤ R → x+h ∈ U ∧ ∀ t : I,
      (actualSurfaceLinearCofactorBound (A.toContinuousLinearEquivOfDetNeZero hD) / 2) * ‖h‖ ≤
        ‖A h + (t : ℝ) • (W (x+h) - A h)‖ := by
  obtain ⟨M⟩ := actual_s3_nondegenerate_original_characteristic_zero_has_true_normalized_link_homotopy
    α hα hU hι s hs hChart hx h0 hD
  exact ⟨M.radius,M.radius_pos,fun h hh => ⟨M.source_contains_closed_norm_window h hh,
    fun t => M.quantitative_lower_bound t h hh⟩⟩

theorem literal_original_normalized_link_to_same_invertible_derivative
    (α : NativeCotangentField) (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    {ι : (Fin 2 → ℝ) → S3} {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    (hι : ContMDiffOn I₂ I₃ ∞ ι U) (s : ℝ) (hs : s^2 = 1)
    (hChart : MapsTo ι U (actualStereo s hs).source) {x : Fin 2 → ℝ} (hx : x ∈ U)
    (h0 : actualS3CharacteristicSurfaceGenerator α ι s hs x = 0)
    (hD : (fderiv ℝ (actualS3CharacteristicSurfaceGenerator α ι s hs) x).det ≠ 0) :
    let W := actualS3CharacteristicSurfaceGenerator α ι s hs
    let A := fderiv ℝ W x
    ∃ R>0, ∃ H : ActualSurfaceLinkFamily R, ∀ (r : ActualSurfaceLinkRadii R) (p : ActualSurfaceUnitLink),
      (H (0,(r,p)) : Fin 2 → ℝ) = actualSurfaceLinkNormalize (A (p : Fin 2 → ℝ)) ∧
      (H (1,(r,p)) : Fin 2 → ℝ) = actualSurfaceLinkNormalize (W (x+(r : ℝ) • (p : Fin 2 → ℝ))) := by
  obtain ⟨M⟩ := actual_s3_nondegenerate_original_characteristic_zero_has_true_normalized_link_homotopy
    α hα hU hι s hs hChart hx h0 hD
  refine ⟨M.radius,M.radius_pos,M.joint_map,?_⟩
  intro r p
  exact ⟨congrArg Subtype.val (M.linear_endpoint r p),M.original_endpoint r p⟩

theorem literal_two_positive_radii_same_original_normalized_boundaries
    (α : NativeCotangentField) (ι : (Fin 2 → ℝ) → S3) (s : ℝ) (hs : s^2 = 1)
    (U : Set (Fin 2 → ℝ)) (x : Fin 2 → ℝ)
    (hD : (fderiv ℝ (actualS3CharacteristicSurfaceGenerator α ι s hs) x).det ≠ 0)
    (M : ActualSurfaceCharacteristicLinearizationLink (actualS3CharacteristicSurfaceGenerator α ι s hs) U x hD)
    (r₀ r₁ : ActualSurfaceLinkRadii M.radius) :
    let W := actualS3CharacteristicSurfaceGenerator α ι s hs
    ∃ H : C(I × ActualSurfaceUnitLink, ActualSurfaceUnitLink),
      (∀ p : ActualSurfaceUnitLink,
        (H (0,p) : Fin 2 → ℝ) = actualSurfaceLinkNormalize (W (x+(r₀ : ℝ) • (p : Fin 2 → ℝ)))) ∧
      (∀ p : ActualSurfaceUnitLink,
        (H (1,p) : Fin 2 → ℝ) = actualSurfaceLinkNormalize (W (x+(r₁ : ℝ) • (p : Fin 2 → ℝ)))) :=
  actual_surface_characteristic_link_at_any_two_good_radii_is_joined M r₀ r₁

#print axioms literal_original_characteristic_convex_blend_has_uniform_linear_lower_bound
#print axioms literal_original_normalized_link_to_same_invertible_derivative
#print axioms literal_two_positive_radii_same_original_normalized_boundaries
end ActualCannasCh11P66NativeCharacteristicLinearizationLinkRAW
