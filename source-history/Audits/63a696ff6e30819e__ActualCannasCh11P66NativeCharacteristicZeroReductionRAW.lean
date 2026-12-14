import CannasHarness.Chapter11ActualS3NativeCharacteristicZeroLocalReduction

/-! The source arc parameterizes the actual first equation, and the
actual zeros of the characteristic generator are precisely the
zeros of the remaining scalar on it. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4800000

noncomputable section
namespace ActualCannasCh11P66NativeCharacteristicZeroReductionRAW
open CannasHarness.Smooth
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3NativeTangent
open Set
open scoped Manifold ContDiff

local instance ch11CharacteristicZeroRAW_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11CharacteristicZeroRAW_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic
local notation "I₂" => 𝓘(ℝ, Fin 2 → ℝ)
local notation "I₃" => 𝓘(ℝ, X)

theorem literal_nonzero_trace_cannot_have_zero_linearization
    (W : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ)
    (hTrace : actualSurfaceCharacteristicDivergence W x ≠ 0) :
    fderiv ℝ W x ≠ 0 := by
  obtain ⟨i,hi⟩ := actual_surface_characteristic_nonzero_trace_supplies_diagonal hTrace
  intro h
  apply hi
  rw [h]
  rfl

theorem literal_same_native_characteristic_zero_reduces_along_true_axis
    (α : NativeCotangentField) (γ : ActualNativeAlternatingField 3) (V : ActualS3NativeTangentField)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hγ : ActualS3NativeVolumeSmoothInTrueCharts γ)
    (hV : ActualS3NativeVectorSmoothInTrueCharts V)
    (hEq : ActualS3NativeCovectorHasTrueExterior α (actualS3NativeVolumeContraction γ V))
    (hVol : ∀ p, γ p ≠ 0) (hPos : ∀ p, 0 < α p (V p))
    {ι : (Fin 2 → ℝ) → S3} {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    (hι : ContMDiffOn I₂ I₃ ∞ ι U) (s : ℝ) (hs : s^2 = 1)
    (hChart : MapsTo ι U (actualStereo s hs).source) {x : Fin 2 → ℝ} (hx : x ∈ U)
    (hImm : Function.Injective (mfderiv I₂ I₃ ι x))
    (hZero : actualS3CharacteristicSurfaceGenerator α ι s hs x = 0) :
    let W := actualS3CharacteristicSurfaceGenerator α ι s hs
    ∃ (i : Fin 2) (e : OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ)),
      x ∈ e.source ∧ e.source ⊆ U ∧
      {v | v ∈ e.source ∧ W v = 0} =
        (fun t : ℝ => e.symm (t • actualSurfaceBasis (actualCharacteristicOtherCoord i))) ''
          {t | t • actualSurfaceBasis (actualCharacteristicOtherCoord i) ∈ e.target ∧
            W (e.symm (t • actualSurfaceBasis (actualCharacteristicOtherCoord i)))
              (actualCharacteristicOtherCoord i) = 0} := by
  obtain ⟨M⟩ := actual_s3_original_characteristic_zero_reduces_to_one_true_scalar_equation
    α γ V hα hγ hV hEq hVol hPos hU hι s hs hChart hx hImm hZero
  exact ⟨M.pivot,M.chart,M.center_mem_source,M.source_subset_original,M.original_zero_set⟩

theorem literal_characteristic_zero_isolated_under_full_determinant
    (α : NativeCotangentField) (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    {ι : (Fin 2 → ℝ) → S3} {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    (hι : ContMDiffOn I₂ I₃ ∞ ι U) (s : ℝ) (hs : s^2 = 1)
    (hChart : MapsTo ι U (actualStereo s hs).source) {x : Fin 2 → ℝ} (hx : x ∈ U)
    (hZero : actualS3CharacteristicSurfaceGenerator α ι s hs x = 0)
    (hDet : (fderiv ℝ (actualS3CharacteristicSurfaceGenerator α ι s hs) x).det ≠ 0) :
    ∃ S : Set (Fin 2 → ℝ), IsOpen S ∧ x ∈ S ∧ S ⊆ U ∧
      ∀ y ∈ S, actualS3CharacteristicSurfaceGenerator α ι s hs y = 0 ↔ y = x :=
  actual_s3_original_characteristic_zero_is_isolated_if_actual_determinant_nonzero
    α hα hU hι s hs hChart hx hZero hDet

#print axioms literal_nonzero_trace_cannot_have_zero_linearization
#print axioms literal_same_native_characteristic_zero_reduces_along_true_axis
#print axioms literal_characteristic_zero_isolated_under_full_determinant
end ActualCannasCh11P66NativeCharacteristicZeroReductionRAW
