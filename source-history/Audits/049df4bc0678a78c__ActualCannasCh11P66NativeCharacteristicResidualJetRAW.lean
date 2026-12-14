import CannasHarness.Chapter11ActualS3NativeCharacteristicResidualJet

/-! Literal new checks: the derivative of the actual same scalar,
with its exact determinant denominator and actual kernel. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5100000

noncomputable section
namespace ActualCannasCh11P66NativeCharacteristicResidualJetRAW
open CannasHarness.Smooth
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3NativeTangent
open Set Filter
open scoped Manifold ContDiff Topology

local instance ch11CharacteristicResidualRAW_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11CharacteristicResidualRAW_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic
local notation "I₂" => 𝓘(ℝ, Fin 2 → ℝ)
local notation "I₃" => 𝓘(ℝ, X)

theorem literal_native_residual_derivative_is_actual_determinant_quotient
    (α : NativeCotangentField) (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    {ι : (Fin 2 → ℝ) → S3} {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    (hι : ContMDiffOn I₂ I₃ ∞ ι U) (s : ℝ) (hs : s^2 = 1)
    (hChart : MapsTo ι U (actualStereo s hs).source) {x : Fin 2 → ℝ}
    (M : ActualSurfaceCharacteristicZeroModel (actualS3CharacteristicSurfaceGenerator α ι s hs) U x)
    {t : ℝ} (ht : t • actualSurfaceBasis (actualCharacteristicOtherCoord M.pivot) ∈ M.chart.target) :
    let W := actualS3CharacteristicSurfaceGenerator α ι s hs
    let j := actualCharacteristicOtherCoord M.pivot
    let g := fun v : ℝ => M.chart.symm (v • actualSurfaceBasis j)
    let D := fderiv ℝ W (g t)
    let a := D (actualSurfaceBasis M.pivot) M.pivot
    a ≠ 0 ∧
      fderiv ℝ (fun v : ℝ => W (g v) j) t 1 = D.det / a := by
  obtain ⟨ha,hr,_,_,_⟩ := actual_s3_original_characteristic_residual_has_literal_determinant_quotient
    α hα hU hι s hs hChart M ht
  exact ⟨ha,hr⟩

theorem literal_flat_original_residual_has_kernel_exactly_true_arc_tangent
    (α : NativeCotangentField) (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    {ι : (Fin 2 → ℝ) → S3} {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    (hι : ContMDiffOn I₂ I₃ ∞ ι U) (s : ℝ) (hs : s^2 = 1)
    (hChart : MapsTo ι U (actualStereo s hs).source) {x : Fin 2 → ℝ}
    (M : ActualSurfaceCharacteristicZeroModel (actualS3CharacteristicSurfaceGenerator α ι s hs) U x)
    {t : ℝ} (ht : t ∈ actualCharacteristicZeroArcDomain M.chart M.pivot) :
    let W := actualS3CharacteristicSurfaceGenerator α ι s hs
    let g := actualCharacteristicZeroArc M.chart M.pivot
    fderiv ℝ (fun v : ℝ => W (g v) (actualCharacteristicOtherCoord M.pivot)) t 1 = 0 →
      (fderiv ℝ W (g t)).toLinearMap.ker = Submodule.span ℝ {fderiv ℝ g t 1} := by
  obtain ⟨_,_,_,_,hKer⟩ := actual_s3_original_characteristic_residual_has_literal_determinant_quotient
    α hα hU hι s hs hChart M ht
  exact hKer

theorem literal_nonzero_determinant_only_gives_signed_scalar_crossing
    (α : NativeCotangentField) (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    {ι : (Fin 2 → ℝ) → S3} {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    (hι : ContMDiffOn I₂ I₃ ∞ ι U) (s : ℝ) (hs : s^2 = 1)
    (hChart : MapsTo ι U (actualStereo s hs).source) {x : Fin 2 → ℝ}
    (M : ActualSurfaceCharacteristicZeroModel (actualS3CharacteristicSurfaceGenerator α ι s hs) U x)
    {t : ℝ} (ht : t ∈ actualCharacteristicZeroArcDomain M.chart M.pivot)
    (hZ : actualS3CharacteristicSurfaceGenerator α ι s hs
      (actualCharacteristicZeroArc M.chart M.pivot t) = 0)
    (hD : (fderiv ℝ (actualS3CharacteristicSurfaceGenerator α ι s hs)
      (actualCharacteristicZeroArc M.chart M.pivot t)).det ≠ 0) :
    let W := actualS3CharacteristicSurfaceGenerator α ι s hs
    let g := actualCharacteristicZeroArc M.chart M.pivot
    let J := fderiv ℝ W (g t)
    let a := J (actualSurfaceBasis M.pivot) M.pivot
    ∀ᶠ u in 𝓝[≠] t,
      u ∈ actualCharacteristicZeroArcDomain M.chart M.pivot ∧
      0 < (J.det / a) * (u-t) * W (g u) (actualCharacteristicOtherCoord M.pivot) :=
  actual_s3_original_characteristic_residual_crosses_at_full_determinant_nonzero
    α hα hU hι s hs hChart M ht hZ hD

#print axioms literal_native_residual_derivative_is_actual_determinant_quotient
#print axioms literal_flat_original_residual_has_kernel_exactly_true_arc_tangent
#print axioms literal_nonzero_determinant_only_gives_signed_scalar_crossing
end ActualCannasCh11P66NativeCharacteristicResidualJetRAW
