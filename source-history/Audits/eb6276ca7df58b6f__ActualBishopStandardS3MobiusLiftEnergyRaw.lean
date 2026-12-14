import CannasHarness.Chapter11HoferNativeBishopS3ConcreteMobiusRows

/-! Literal audit of the original round disk, the real-valued height
translation, and the actual fixed characteristic filling. This test
does not select a blow-up point or assume a normalized Bishop family. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 600000
noncomputable section
open Set Filter Function Metric Topology Manifold Bundle
open scoped ContDiff Manifold ENNReal
open CannasHarness.Smooth
open Ch11ActualStandardS3Radial Ch11HoferNativeStandardS3 Ch11HoferEnergy Ch11HoferNativeDisk
open Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "S" => NativeWeinsteinS3
local notation "IP" => 𝓘(ℝ,P)
local notation "IS" => 𝓘(ℝ,E₃)
local notation "K" => nativeHoferRoundClosedDisk 1
local notation "iota" => nativeHoferS3PlaneProjection
local notation "alpha" => actualWeinsteinStandardAlphaS3
local notation "J" => nativeHoferStandardS3J
local notation "X" => nativeHoferStandardS3Reeb

private abbrev F := nativeBishopStandardS3ConcreteShrinkingMobiusFamily

local notation "e" => nativeBishopS3ShrinkingMobiusRadius
local notation "p" => nativeBishopS3EscapingMobiusParameter

theorem actual_concrete_standard_S3_fixed_characteristic_and_finite_Hofer_raw :
    let C := nativeFixedCharacteristicContactArea alpha iota K
    IsEmbedding (fun z : K=>iota z.val) ∧
    (∀ z : P,Injective (mfderiv IP IS iota z)) ∧
    (∀ v : P,Form.eval₁ alpha (iota 0) (mfderiv IP IS iota 0 v)=0) ∧
    0≤C ∧ ENNReal.ofReal C<(∞:ℝ≥0∞) ∧
    (∀ n,0≤nativeDiskSignedBoundaryAction alpha (F.projection n) 1 ∧
      |nativeDiskSignedBoundaryAction alpha (F.projection n) 1|≤C ∧
      actualOpenDomainHoferEnergy alpha (F.projection n) (F.height n) (nativeHoferRoundDisk 1)=
        ENNReal.ofReal (nativeDiskSignedBoundaryAction alpha (F.projection n) 1) ∧
      actualOpenDomainHoferEnergy alpha (F.projection n) (F.height n) (nativeHoferRoundDisk 1)≤
        ENNReal.ofReal C) := by
  obtain ⟨hC,hT,hBound⟩ := native_bishop_S3_mobius_true_actual_family_bounded_Hofer_budget e p
    native_bishop_S3_shrinking_mobius_radius_pos
    (fun n=>(native_bishop_S3_shrinking_mobius_radius_lt_one n).le)
    (fun n=>(native_bishop_S3_escaping_mobius_parameter_unit_open n).2.2)
  exact ⟨native_bishop_standard_S3_common_compact_filling_embedded,
    native_bishop_standard_S3_affine_filling_immersive,native_bishop_standard_S3_affine_filling_origin_actual_characteristic,
    hC,hT,hBound⟩

theorem actual_concrete_standard_S3_separate_lifts_boundary_and_C0_raw :
    Pairwise (fun n m=>Disjoint ((fun z=>(F.height n z,F.projection n z)) '' K)
      ((fun z=>(F.height m z,F.projection m z)) '' K)) ∧
    Pairwise (fun n m=>Disjoint (F.projection n '' nativeRoundBoundary 1)
      (F.projection m '' nativeRoundBoundary 1)) ∧
    TendstoUniformlyOn (fun n z=>(F.height n z,(F.projection n z).val))
      (fun _ : P=>((0:ℝ),(iota 0).val)) atTop K := by
  let he := native_bishop_S3_shrinking_mobius_radius_pos
  let hE := fun n=>(native_bishop_S3_shrinking_mobius_radius_lt_one n).le
  let hp := fun n=>(native_bishop_S3_escaping_mobius_parameter_unit_open n).2.2
  have hI := native_bishop_S3_shrinking_mobius_radius_strictAnti.injective
  exact ⟨native_bishop_S3_mobius_distinct_actual_lifted_disk_images e p he hE hp hI,
    native_bishop_S3_mobius_distinct_actual_boundary_traces e p he hE hp hI,
    native_bishop_S3_concrete_mobius_actual_observations_uniformly_collapse⟩

#print axioms actual_concrete_standard_S3_fixed_characteristic_and_finite_Hofer_raw
#print axioms actual_concrete_standard_S3_separate_lifts_boundary_and_C0_raw
