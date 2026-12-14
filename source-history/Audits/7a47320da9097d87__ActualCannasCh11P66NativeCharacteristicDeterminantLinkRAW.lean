import CannasHarness.Chapter11ActualS3NativeCharacteristicDeterminantLink

/-! Independent literal native type checks. In particular the nonzero
determinant is that of the actual derivative of the actual generator,
and the maps use the actual sup-norm link across the same radii. -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace ActualCannasP66DeterminantLinkAudit
open CannasHarness.Smooth.Ch11ActualS3NativeTangent
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
open Set unitInterval
open scoped Topology ContDiff Manifold

local notation "P" => (Fin 2 → ℝ)
local notation "L" => {p : P // ‖p‖ = 1}
local notation "I₂" => 𝓘(ℝ, ActualSurfaceCoord)
local notation "I₃" => 𝓘(ℝ, X)

local instance ch11DetRaw_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11DetRaw_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

theorem actual_operator_path_keeps_literal_sign (D : P →L[ℝ] P) (hD : D.det ≠ 0) :
    ∃ A : C(I, P →L[ℝ] P), A 0 = D ∧ ∀ t : I,
      (A t).det ≠ 0 ∧ 0 < (if 0<D.det then (1 : ℝ) else -1) * (A t).det :=
  ⟨actualSurfaceSignedColumnPath D,actual_surface_signed_column_path_start D,fun t =>
    ⟨actual_surface_signed_column_path_det_ne_zero D hD t,
      actual_surface_signed_column_path_strictly_signed D hD t⟩⟩

theorem actual_joint_path_through_actual_link_homeomorphisms (D : P →L[ℝ] P) (hD : D.det ≠ 0) :
    ∃ H : C(I × L,L), ∀ t : I, ∃ e : L ≃ₜ L, ∀ p : L, H (t,p) = e p :=
  ⟨actualSurfaceSignedColumnLinkHomotopy D hD,fun t =>
    ⟨actualSurfaceNormalizedLinearLinkHomeomorph (actualSurfaceSignedColumnPathEquiv D hD t),
      actual_surface_signed_column_homotopy_every_slice D hD t⟩⟩

theorem actual_native_original_unit_links_with_same_chart_at_all_radii
    (α : NativeCotangentField) (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    {ι : ActualSurfaceCoord → S3} {U : Set ActualSurfaceCoord} (hU : IsOpen U)
    (hι : ContMDiffOn I₂ I₃ ∞ ι U) (s : ℝ) (hs : s^2 = 1)
    (hChart : MapsTo ι U (actualStereo s hs).source)
    {x : ActualSurfaceCoord} (hx : x ∈ U)
    (hZero : actualS3CharacteristicSurfaceGenerator α ι s hs x = 0)
    (hD : (fderiv ℝ (actualS3CharacteristicSurfaceGenerator α ι s hs) x).det ≠ 0) :
    let W := actualS3CharacteristicSurfaceGenerator α ι s hs
    let D := fderiv ℝ W x
    ∃ R : ℝ, 0<R ∧ (∀ v : P, ‖v‖ ≤ R → x+v ∈ U) ∧
      ∃ H : C(I × (↥(Ioc (0 : ℝ) R) × L),L),
        (∀ (r : ↥(Ioc (0 : ℝ) R)) (p : L), (H (0,(r,p)) : P) =
          ‖W (x + (r : ℝ) • (p : P))‖⁻¹ • W (x + (r : ℝ) • (p : P))) ∧
        ((0<D.det → ∀ (r : ↥(Ioc (0 : ℝ) R)) (p : L), H (1,(r,p)) = p) ∧
         (D.det<0 → ∀ (r : ↥(Ioc (0 : ℝ) R)) (p : L),
           (H (1,(r,p)) : P) = ![(p : P) 0,-(p : P) 1])) := by
  obtain ⟨R,hR,hS,H,h0,_,hEnd⟩ := actual_s3_characteristic_unit_links_join_literal_sign_models
    α hα hU hι s hs hChart hx hZero hD
  exact ⟨R,hR,hS,H,h0,hEnd⟩

#print axioms actual_operator_path_keeps_literal_sign
#print axioms actual_joint_path_through_actual_link_homeomorphisms
#print axioms actual_native_original_unit_links_with_same_chart_at_all_radii
end ActualCannasP66DeterminantLinkAudit
