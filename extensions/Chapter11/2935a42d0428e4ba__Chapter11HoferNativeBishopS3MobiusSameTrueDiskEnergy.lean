import CannasHarness.Chapter11HoferNativeBishopS3MobiusIntrinsicArea
import CannasHarness.Chapter11HoferNativeBishopS3MobiusBoundaryPushforward

/-! Every genuine cutoff mass and the actual compatible Hofer disk energy
agree for the two parametrizations, and are governed by the exact
oriented area in the same fixed filling rather than by the gradient cap. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 23500000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Function Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11ActualStandardS3Radial Ch11HoferNativeStandardS3 Ch11HoferNativeSphereTangentLift
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "α" => actualWeinsteinStandardAlphaS3
local notation "X" => nativeHoferStandardS3Reeb
local notation "J" => nativeHoferStandardS3J
local notation "ι" => nativeHoferS3PlaneProjection
local notation "K" => nativeHoferRoundClosedDisk 1
local notation "D" => nativeHoferRoundDisk 1
local notation "F" => nativeBishopStandardS3ConcreteShrinkingMobiusFamily
local notation "G" => nativeBishopS3ActualZeroParameterRadialRows
local notation "area" => nativeBishopS3ActualFillingSignedArea
local notation "e" => nativeBishopS3ShrinkingMobiusRadius

private theorem native_bishop_actual_S3_row_disk_energy_and_each_cutoff_from_action
    (U : NativeFixedCharacteristicBishopFamily α X J 1 ι K) (n : ℕ) :
    let a := nativeDiskSignedBoundaryAction α (U.projection n) 1
    0≤a ∧ actualOpenDomainHoferEnergy α (U.projection n) (U.height n) D=ENNReal.ofReal a ∧
    ∀ c : AdmissibleHoferCutoff,
      (∫⁻ q in D,ENNReal.ofReal (actualHoferDensity α (U.projection n) (U.height n) c.toFun q) ∂volume)=
        ENNReal.ofReal (c.toFun (U.boundaryHeight n)*a) := by
  have hα := native_hofer_S3_standard_alpha_smooth
  have hX := native_hofer_S3_standard_is_normalized_Reeb
  have hJ := native_horizontal_strict_J_nonnegative α J native_hofer_S3_J_strict_positive
  have h := actual_native_disk_hofer_energy_eq_signed_boundary α hα X hX (fun p v=>J p v)
    (U.projection n) (U.height n) (U.isOpen_neighborhood n) (U.projection_smooth n) (U.height_smooth n)
    1 zero_lt_one (U.roundClosed_subset n) (U.disk_CR n) hJ (U.boundaryHeight n) (U.disk_constant_height n)
  refine ⟨h.1,h.2.1,fun c=>?_⟩
  exact actual_native_disk_cutoff_mass_eq_weighted_action α hα X hX (fun p v=>J p v)
    (U.projection n) (U.height n) (U.isOpen_neighborhood n) (U.projection_smooth n) (U.height_smooth n)
    1 zero_lt_one (U.roundClosed_subset n) (U.disk_CR n) hJ (U.boundaryHeight n) (U.disk_constant_height n) c

theorem native_bishop_S3_both_actual_rows_same_true_disk_energy_and_all_cutoffs (n : ℕ) :
    let A := area (e n)
    0≤A ∧
    actualOpenDomainHoferEnergy α ((F).projection n) ((F).height n) D=ENNReal.ofReal A ∧
    actualOpenDomainHoferEnergy α ((G).projection n) ((G).height n) D=ENNReal.ofReal A ∧
    ∀ c : AdmissibleHoferCutoff,
      (∫⁻ q in D,ENNReal.ofReal (actualHoferDensity α ((F).projection n) ((F).height n) c.toFun q) ∂volume)=
          ENNReal.ofReal (c.toFun 0*A) ∧
      (∫⁻ q in D,ENNReal.ofReal (actualHoferDensity α ((G).projection n) ((G).height n) c.toFun q) ∂volume)=
          ENNReal.ofReal (c.toFun 0*A) := by
  obtain ⟨hf,hg⟩ := native_bishop_S3_both_actual_rows_signed_action_equal_true_filling_area n
  have hF := native_bishop_actual_S3_row_disk_energy_and_each_cutoff_from_action F n
  have hG := native_bishop_actual_S3_row_disk_energy_and_each_cutoff_from_action G n
  dsimp only at hF hG
  rw [hf] at hF
  rw [hg] at hG
  exact ⟨hF.1,hF.2.1,hG.2.1,fun c=>⟨hF.2.2 c,hG.2.2 c⟩⟩

private theorem native_bishop_actual_S3_explicit_source_measure_total_from_action
    (U : NativeFixedCharacteristicBishopFamily α X J 1 ι K) (n : ℕ) :
    nativeHoferOriginalFixedAngleCircleMeasure α (U.projection n) 1 univ=
      ENNReal.ofReal (nativeDiskSignedBoundaryAction α (U.projection n) 1) := by
  have hα := native_hofer_S3_standard_alpha_smooth
  have hX := native_hofer_S3_standard_is_normalized_Reeb
  have hJJ := native_hofer_S3_J_square
  have hJ := native_horizontal_strict_J_nonnegative α J native_hofer_S3_J_strict_positive
  have hB := actual_native_bishop_fixed_angle_and_circle_total_common_finite_budget U zero_lt_one
    hα hX hJJ hJ isOpen_univ native_hofer_S3_plane_projection_smooth.contMDiffOn
    (native_hofer_round_closed_disk_isCompact zero_le_one) (subset_univ _)
  have h := hB.2.2 n (0:P) 1 zero_lt_one
  exact (congrArg (fun μ : Measure P=>μ univ) h.1).symm.trans h.2.2.2.1

theorem native_bishop_S3_both_actual_source_boundary_totals_are_same_filling_area (n : ℕ) :
    let A := area (e n)
    nativeHoferOriginalFixedAngleCircleMeasure α ((F).projection n) 1 univ=ENNReal.ofReal A ∧
    nativeHoferOriginalFixedAngleCircleMeasure α ((G).projection n) 1 univ=ENNReal.ofReal A := by
  obtain ⟨hf,hg⟩ := native_bishop_S3_both_actual_rows_signed_action_equal_true_filling_area n
  exact ⟨(native_bishop_actual_S3_explicit_source_measure_total_from_action F n).trans (congrArg ENNReal.ofReal hf),
    (native_bishop_actual_S3_explicit_source_measure_total_from_action G n).trans (congrArg ENNReal.ofReal hg)⟩

#print axioms native_bishop_S3_both_actual_rows_same_true_disk_energy_and_all_cutoffs
#print axioms native_bishop_S3_both_actual_source_boundary_totals_are_same_filling_area
end CannasHarness.Smooth.Ch11HoferNativeBubble
