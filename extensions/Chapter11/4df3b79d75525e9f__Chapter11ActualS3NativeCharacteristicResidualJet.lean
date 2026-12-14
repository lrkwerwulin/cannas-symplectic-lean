import CannasHarness.Chapter11ActualCharacteristicResidualArcJet
import CannasHarness.Chapter11ActualS3NativeCharacteristicZeroLocalReduction
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The exact jet of the remaining scalar for the already accepted
original characteristic zero model. The sign describes only scalar
crossing along the true local arc, not planar phase portraits. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6900000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates
open Set Filter
open scoped Manifold ContDiff Topology

local instance ch11CharacteristicResidual_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11CharacteristicResidual_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic
local notation "I₂" => 𝓘(ℝ, ActualSurfaceCoord)
local notation "I₃" => 𝓘(ℝ, X)

theorem actual_characteristic_scalar_nonzero_deriv_signed_crossing
    {f : ℝ → ℝ} {t r : ℝ} (hd : HasDerivAt f r t) (hZero : f t = 0) (hr : r ≠ 0) :
    ∀ᶠ u in 𝓝[≠] t, 0 < r * (u-t) * f u := by
  have hC : Tendsto (fun _ : ℝ => r) (𝓝[≠] t) (𝓝 r) := tendsto_const_nhds
  have hPos : ∀ᶠ u in 𝓝[≠] t, 0 < r * slope f t u :=
    (hC.mul hd.tendsto_slope).eventually (Ioi_mem_nhds (mul_self_pos.mpr hr))
  filter_upwards [hPos, (self_mem_nhdsWithin : ({t}ᶜ : Set ℝ) ∈ 𝓝[≠] t)] with u hu hne
  have hdiff : u-t ≠ 0 := sub_ne_zero.mpr (by simpa only [mem_compl_iff,mem_singleton_iff] using hne)
  rw [slope_def_field,hZero,sub_zero] at hu
  have hSq := mul_pos hu (mul_self_pos.mpr hdiff)
  have he : (r * (f u / (u-t))) * ((u-t)*(u-t)) = r * (u-t) * f u := by
    field_simp [hdiff]
  rwa [he] at hSq

theorem actual_surface_characteristic_zero_model_residual_has_exact_first_jet
    {W : ActualSurfaceCoord → ActualSurfaceCoord} {U : Set ActualSurfaceCoord}
    {x : ActualSurfaceCoord} (M : ActualSurfaceCharacteristicZeroModel W U x)
    (hU : IsOpen U) (hW : ContDiffOn ℝ ∞ W U)
    {t : ℝ} (ht : t ∈ actualCharacteristicZeroArcDomain M.chart M.pivot) :
    let g := actualCharacteristicZeroArc M.chart M.pivot
    let D := fderiv ℝ W (g t)
    let v := fderiv ℝ g t 1
    let a := D (actualSurfaceBasis M.pivot) M.pivot
    let r := fderiv ℝ (actualCharacteristicResidual W M.pivot M.chart) t 1
    a ≠ 0 ∧ r = D.det / a ∧ (r ≠ 0 ↔ D.det ≠ 0) ∧
      (0 < r ↔ (0 < D.det ∧ 0 < a) ∨ (D.det < 0 ∧ a < 0)) ∧
      (r = 0 → D.toLinearMap.ker = Submodule.span ℝ {v}) := by
  have hz := M.source_subset_original
    (actual_characteristic_zero_arc_has_literal_coordinates W M.pivot M.chart
      M.chart_is_literal_replacement t ht).1
  have hD := (hW.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  exact actual_characteristic_residual_det_jet_and_degenerate_kernel W M.pivot M.chart
    M.chart_is_literal_replacement M.chart_inverse_smooth ht hD

theorem actual_s3_original_characteristic_residual_has_literal_determinant_quotient
    (α : NativeCotangentField) (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    {ι : ActualSurfaceCoord → S3} {U : Set ActualSurfaceCoord} (hU : IsOpen U)
    (hι : ContMDiffOn I₂ I₃ ∞ ι U) (s : ℝ) (hs : s^2 = 1)
    (hChart : MapsTo ι U (actualStereo s hs).source)
    {x : ActualSurfaceCoord}
    (M : ActualSurfaceCharacteristicZeroModel (actualS3CharacteristicSurfaceGenerator α ι s hs) U x)
    {t : ℝ} (ht : t ∈ actualCharacteristicZeroArcDomain M.chart M.pivot) :
    let W := actualS3CharacteristicSurfaceGenerator α ι s hs
    let g := actualCharacteristicZeroArc M.chart M.pivot
    let D := fderiv ℝ W (g t)
    let u := fderiv ℝ g t 1
    let a := D (actualSurfaceBasis M.pivot) M.pivot
    let r := fderiv ℝ (actualCharacteristicResidual W M.pivot M.chart) t 1
    a ≠ 0 ∧ r = D.det / a ∧ (r ≠ 0 ↔ D.det ≠ 0) ∧
      (0 < r ↔ (0 < D.det ∧ 0 < a) ∨ (D.det < 0 ∧ a < 0)) ∧
      (r = 0 → D.toLinearMap.ker = Submodule.span ℝ {u}) :=
  actual_surface_characteristic_zero_model_residual_has_exact_first_jet M hU
    (actual_s3_characteristic_surface_generator_is_smooth_on_true_patch hα hU hι s hs hChart) ht

theorem actual_s3_original_characteristic_residual_crosses_at_full_determinant_nonzero
    (α : NativeCotangentField) (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    {ι : ActualSurfaceCoord → S3} {U : Set ActualSurfaceCoord} (hU : IsOpen U)
    (hι : ContMDiffOn I₂ I₃ ∞ ι U) (s : ℝ) (hs : s^2 = 1)
    (hChart : MapsTo ι U (actualStereo s hs).source)
    {x : ActualSurfaceCoord}
    (M : ActualSurfaceCharacteristicZeroModel (actualS3CharacteristicSurfaceGenerator α ι s hs) U x)
    {t : ℝ} (ht : t ∈ actualCharacteristicZeroArcDomain M.chart M.pivot)
    (hZero : actualS3CharacteristicSurfaceGenerator α ι s hs
      (actualCharacteristicZeroArc M.chart M.pivot t) = 0)
    (hDet : (fderiv ℝ (actualS3CharacteristicSurfaceGenerator α ι s hs)
      (actualCharacteristicZeroArc M.chart M.pivot t)).det ≠ 0) :
    let W := actualS3CharacteristicSurfaceGenerator α ι s hs
    let g := actualCharacteristicZeroArc M.chart M.pivot
    let D := fderiv ℝ W (g t)
    let a := D (actualSurfaceBasis M.pivot) M.pivot
    let b := actualCharacteristicResidual W M.pivot M.chart
    ∀ᶠ u in 𝓝[≠] t,
      u ∈ actualCharacteristicZeroArcDomain M.chart M.pivot ∧ 0 < (D.det / a) * (u-t) * b u := by
  let W := actualS3CharacteristicSurfaceGenerator α ι s hs
  let g := actualCharacteristicZeroArc M.chart M.pivot
  let D := fderiv ℝ W (g t)
  let a := D (actualSurfaceBasis M.pivot) M.pivot
  let b := actualCharacteristicResidual W M.pivot M.chart
  obtain ⟨hA,hR,_,_,_⟩ := actual_s3_original_characteristic_residual_has_literal_determinant_quotient
    α hα hU hι s hs hChart M ht
  have hBn : (actualCharacteristicZeroArcDomain M.chart M.pivot) ∈ 𝓝 t :=
    (actual_characteristic_zero_arc_domain_open M.chart M.pivot).mem_nhds ht
  have hSmooth : ContDiffOn ℝ ∞ b (actualCharacteristicZeroArcDomain M.chart M.pivot) :=
    actual_surface_characteristic_zero_model_residual_is_smooth M
      (actual_s3_characteristic_surface_generator_is_smooth_on_true_patch hα hU hι s hs hChart)
  have hbd : HasDerivAt b (D.det / a) t := by
    have hd : HasDerivAt b (fderiv ℝ b t 1) t :=
      ((hSmooth.contDiffAt hBn).differentiableAt (by simp)).hasFDerivAt.hasDerivAt
    change fderiv ℝ b t 1 = D.det / a at hR
    rwa [hR] at hd
  have hB0 : b t = 0 := congrArg (fun w : ActualSurfaceCoord => w (actualCharacteristicOtherCoord M.pivot)) hZero
  have hCross := actual_characteristic_scalar_nonzero_deriv_signed_crossing hbd hB0 (div_ne_zero hDet hA)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hBn, hCross] with u hu hc
  exact ⟨hu,hc⟩

#print axioms actual_characteristic_scalar_nonzero_deriv_signed_crossing
#print axioms actual_surface_characteristic_zero_model_residual_has_exact_first_jet
#print axioms actual_s3_original_characteristic_residual_has_literal_determinant_quotient
#print axioms actual_s3_original_characteristic_residual_crosses_at_full_determinant_nonzero
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
