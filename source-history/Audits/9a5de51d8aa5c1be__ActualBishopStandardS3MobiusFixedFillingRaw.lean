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

theorem actual_concrete_standard_S3_original_row_literal_raw (n : ℕ) (z : P) :
    let e : ℝ := 1/((n:ℝ)+2)
    let p : ℝ := 1-e^3
    let w := Complex.equivRealProdCLM.symm z
    F.filling n z=Complex.equivRealProdCLM ((e:ℂ)*((w-(p:ℂ))/(1-(p:ℂ)*w))) ∧
      F.projection n z=iota (F.filling n z) ∧
      F.height n z=(1/4:ℝ)*Real.log (nativeHoferRadiusSq (F.filling n z)+1)
        -(1/4:ℝ)*Real.log (1+e^2) :=
  ⟨rfl,rfl,rfl⟩

theorem actual_concrete_standard_S3_given_disk_fields_raw (n : ℕ) :
    IsOpen (F.neighborhood n) ∧ K⊆F.neighborhood n ∧
      ContDiffOn ℝ ∞ (F.filling n) (F.neighborhood n) ∧
      ContMDiffOn IP IS ∞ (F.projection n) (F.neighborhood n) ∧
      ContDiffOn ℝ ∞ (F.height n) (F.neighborhood n) ∧
      InjOn (F.filling n) (nativeHoferRoundDisk 1) ∧ MapsTo (F.filling n) K K ∧
      (∀ z∈nativeHoferRoundDisk 1,
        CylindricalCRAt alpha X (J (F.projection n z)) (F.projection n) (F.height n) z) ∧
      (∀ z∈nativeRoundBoundary 1,F.height n z=0 ∧ F.projection n z=iota (F.filling n z)) :=
  ⟨F.isOpen_neighborhood n,F.roundClosed_subset n,F.filling_smooth n,F.projection_smooth n,
    F.height_smooth n,F.filling_injective n,F.filling_image n,F.disk_CR n,
    fun z hz=>⟨F.disk_constant_height n z hz,F.boundary_filling n z hz⟩⟩

#print axioms actual_concrete_standard_S3_original_row_literal_raw
#print axioms actual_concrete_standard_S3_given_disk_fields_raw
