import CannasHarness.Chapter11ActualCharacteristicZeroLocalReduction
import CannasHarness.Chapter11ActualS3NativeSurfaceCharacteristicSingularTrace

/-! The true nonzero characteristic trace supplies a genuine
one-coordinate inverse chart at the same surface zero. The two
equations are exactly one scalar equation along an immersed injective
coordinate arc. Nothing assumes that this scalar zero is isolated. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6200000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates
open Set
open scoped Manifold ContDiff

local instance ch11CharacteristicZeroLocal_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11CharacteristicZeroLocal_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic
local notation "I₂" => 𝓘(ℝ, ActualSurfaceCoord)
local notation "I₃" => 𝓘(ℝ, X)

theorem actual_surface_characteristic_nonzero_trace_supplies_diagonal
    {W : ActualSurfaceCoord → ActualSurfaceCoord} {x : ActualSurfaceCoord}
    (hTrace : actualSurfaceCharacteristicDivergence W x ≠ 0) :
    ∃ i : Fin 2, fderiv ℝ W x (actualSurfaceBasis i) i ≠ 0 := by
  by_cases h₀ : fderiv ℝ W x (actualSurfaceBasis 0) 0 = 0
  · refine ⟨1,?_⟩
    intro h₁
    exact hTrace (by rw [actualSurfaceCharacteristicDivergence,h₀,h₁,zero_add])
  · exact ⟨0,h₀⟩

structure ActualSurfaceCharacteristicZeroModel
    (W : ActualSurfaceCoord → ActualSurfaceCoord) (U : Set ActualSurfaceCoord)
    (x : ActualSurfaceCoord) where
  pivot : Fin 2
  chart : OpenPartialHomeomorph ActualSurfaceCoord ActualSurfaceCoord
  center_mem_source : x ∈ chart.source
  source_subset_original : chart.source ⊆ U
  chart_is_literal_replacement :
    (chart : ActualSurfaceCoord → ActualSurfaceCoord) = actualCharacteristicZeroReplacement W pivot
  chart_smooth : ContDiffOn ℝ ∞ (chart : ActualSurfaceCoord → ActualSurfaceCoord) chart.source
  chart_inverse_smooth : ContDiffOn ℝ ∞ (chart.symm : ActualSurfaceCoord → ActualSurfaceCoord) chart.target
  center_in_arc_domain :
    x (actualCharacteristicOtherCoord pivot) ∈ actualCharacteristicZeroArcDomain chart pivot
  arc_value_at_center :
    actualCharacteristicZeroArc chart pivot (x (actualCharacteristicOtherCoord pivot)) = x
  arc_is_smooth :
    ContDiffOn ℝ ∞ (actualCharacteristicZeroArc chart pivot)
      (actualCharacteristicZeroArcDomain chart pivot)
  arc_is_injective :
    InjOn (actualCharacteristicZeroArc chart pivot) (actualCharacteristicZeroArcDomain chart pivot)
  arc_has_nonzero_velocity :
    ∀ t ∈ actualCharacteristicZeroArcDomain chart pivot,
      fderiv ℝ (actualCharacteristicZeroArc chart pivot) t 1 ≠ 0
  original_zero_set :
    {v | v ∈ chart.source ∧ W v = 0} = (actualCharacteristicZeroArc chart pivot) ''
      {t | t ∈ actualCharacteristicZeroArcDomain chart pivot ∧
        W (actualCharacteristicZeroArc chart pivot t) (actualCharacteristicOtherCoord pivot) = 0}

theorem actual_surface_characteristic_zero_model_of_nonzero_trace
    {W : ActualSurfaceCoord → ActualSurfaceCoord} {U : Set ActualSurfaceCoord}
    (hU : IsOpen U) (hW : ContDiffOn ℝ ∞ W U) {x : ActualSurfaceCoord} (hx : x ∈ U)
    (hZero : W x = 0) (hTrace : actualSurfaceCharacteristicDivergence W x ≠ 0) :
    Nonempty (ActualSurfaceCharacteristicZeroModel W U x) := by
  obtain ⟨i,hi⟩ := actual_surface_characteristic_nonzero_trace_supplies_diagonal hTrace
  obtain ⟨e,he,hSub,hRep,hCont,hInv⟩ :=
    actual_characteristic_local_replacement_has_true_smooth_chart hU hW hx i hi
  have hPivot : W x i = 0 := congrArg (fun v : ActualSurfaceCoord => v i) hZero
  obtain ⟨hCenter,hValue⟩ :=
    actual_characteristic_zero_arc_contains_every_true_component_zero W i e hRep he hPivot
  exact ⟨⟨i,e,he,hSub,hRep,hCont,hInv,hCenter,hValue,
    actual_characteristic_zero_arc_smooth_on e i hInv,
    actual_characteristic_zero_arc_injective_on W i e hRep,
    fun _ ht => actual_characteristic_zero_arc_velocity_nonzero W i e hRep hInv ht,
    actual_characteristic_zero_set_is_true_scalar_arc_image W i e hRep⟩⟩

theorem actual_surface_characteristic_zero_model_residual_is_smooth
    {W : ActualSurfaceCoord → ActualSurfaceCoord} {U : Set ActualSurfaceCoord}
    {x : ActualSurfaceCoord} (M : ActualSurfaceCharacteristicZeroModel W U x)
    (hW : ContDiffOn ℝ ∞ W U) :
    ContDiffOn ℝ ∞ (fun t =>
      W (actualCharacteristicZeroArc M.chart M.pivot t) (actualCharacteristicOtherCoord M.pivot))
      (actualCharacteristicZeroArcDomain M.chart M.pivot) := by
  have hMap : MapsTo (actualCharacteristicZeroArc M.chart M.pivot)
      (actualCharacteristicZeroArcDomain M.chart M.pivot) U := by
    intro t ht
    exact M.source_subset_original ((actual_characteristic_zero_arc_has_literal_coordinates
      W M.pivot M.chart M.chart_is_literal_replacement t ht).1)
  exact (contDiff_apply ℝ ℝ (actualCharacteristicOtherCoord M.pivot)).comp_contDiffOn
    (hW.comp M.arc_is_smooth hMap)

theorem actual_s3_original_characteristic_zero_reduces_to_one_true_scalar_equation
    (α : NativeCotangentField) (γ : ActualNativeAlternatingField 3) (V : ActualS3NativeTangentField)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hγ : ActualS3NativeVolumeSmoothInTrueCharts γ)
    (hV : ActualS3NativeVectorSmoothInTrueCharts V)
    (hEq : ActualS3NativeCovectorHasTrueExterior α (actualS3NativeVolumeContraction γ V))
    (hVol : ∀ p, γ p ≠ 0) (hPos : ∀ p, 0 < α p (V p))
    {ι : ActualSurfaceCoord → S3} {U : Set ActualSurfaceCoord} (hU : IsOpen U)
    (hι : ContMDiffOn I₂ I₃ ∞ ι U) (s : ℝ) (hs : s^2 = 1)
    (hChart : MapsTo ι U (actualStereo s hs).source) {x : ActualSurfaceCoord} (hx : x ∈ U)
    (hImm : Function.Injective (actualS3CharacteristicSurfaceDerivative ι x))
    (hZero : actualS3CharacteristicSurfaceGenerator α ι s hs x = 0) :
    Nonempty (ActualSurfaceCharacteristicZeroModel (actualS3CharacteristicSurfaceGenerator α ι s hs) U x) :=
  actual_surface_characteristic_zero_model_of_nonzero_trace hU
    (actual_s3_characteristic_surface_generator_is_smooth_on_true_patch hα hU hι s hs hChart)
    hx hZero (actual_s3_original_characteristic_generator_zero_has_nonzero_trace α γ V
      hα hγ hV hEq hVol hPos hU hι s hs hChart hx hImm hZero).2

theorem actual_s3_original_characteristic_zero_is_isolated_if_actual_determinant_nonzero
    (α : NativeCotangentField) (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    {ι : ActualSurfaceCoord → S3} {U : Set ActualSurfaceCoord} (hU : IsOpen U)
    (hι : ContMDiffOn I₂ I₃ ∞ ι U) (s : ℝ) (hs : s^2 = 1)
    (hChart : MapsTo ι U (actualStereo s hs).source) {x : ActualSurfaceCoord} (hx : x ∈ U)
    (hZero : actualS3CharacteristicSurfaceGenerator α ι s hs x = 0)
    (hDet : (fderiv ℝ (actualS3CharacteristicSurfaceGenerator α ι s hs) x).det ≠ 0) :
    ∃ S : Set ActualSurfaceCoord, IsOpen S ∧ x ∈ S ∧ S ⊆ U ∧
      ∀ y ∈ S, actualS3CharacteristicSurfaceGenerator α ι s hs y = 0 ↔ y = x := by
  have hW := actual_s3_characteristic_surface_generator_is_smooth_on_true_patch hα hU hι s hs hChart
  obtain ⟨S,hS,hxS,hUnique⟩ := actual_surface_characteristic_det_nonzero_zero_is_locally_unique
    (hW.contDiffAt (hU.mem_nhds hx)) hZero hDet
  exact ⟨S ∩ U,hS.inter hU,⟨hxS,hx⟩,inter_subset_right,fun y hy => hUnique y hy.1⟩

#print axioms actual_surface_characteristic_nonzero_trace_supplies_diagonal
#print axioms actual_surface_characteristic_zero_model_of_nonzero_trace
#print axioms actual_surface_characteristic_zero_model_residual_is_smooth
#print axioms actual_s3_original_characteristic_zero_reduces_to_one_true_scalar_equation
#print axioms actual_s3_original_characteristic_zero_is_isolated_if_actual_determinant_nonzero
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
