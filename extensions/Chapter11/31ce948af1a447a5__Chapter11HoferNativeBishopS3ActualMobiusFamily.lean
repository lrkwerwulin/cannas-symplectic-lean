import CannasHarness.Chapter11HoferNativeBishopS3ActualFixedFilling
import CannasHarness.Chapter11HoferNativeFixedCharacteristicDiskFamilyBudget
import CannasHarness.Chapter11HoferNativeBishopRescaledFamily

/-! Literal given-disk family from the already validated standard
contact sphere and actual source-disk automorphisms. The same affine
projection supplies the filling for every row; normalize the actual
boundary height to zero by a real translation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 1450000
noncomputable section
open Set Function Metric Topology Manifold Bundle
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11ActualStandardS3Radial Ch11HoferNativeStandardS3 Ch11HoferNativeSphereTangentLift
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "S" => NativeWeinsteinS3
local notation "IP" => 𝓘(ℝ,P)
local notation "IS" => 𝓘(ℝ,E₃)
local notation "iota" => nativeHoferS3PlaneProjection
local notation "a₀" => nativeHoferS3PlaneHeight
local notation "alpha" => actualWeinsteinStandardAlphaS3
local notation "X" => nativeHoferStandardS3Reeb
local notation "J" => nativeHoferStandardS3J
local notation "K" => nativeHoferRoundClosedDisk 1

def nativeBishopS3UnitBoundaryTranslation (a : ℝ) : ℝ :=
  (1/4:ℝ)*Real.log (1+a^2)

def nativeBishopS3MobiusHeight (p a : ℝ) (z : P) : ℝ :=
  a₀ (nativeBishopScaledDiskMobius p a z)-nativeBishopS3UnitBoundaryTranslation a

theorem native_bishop_S3_mobius_actual_shifted_CR (p a : ℝ) (z : P)
    (hz : z∈nativeBishopDiskMobiusDomain p) :
    CylindricalCRAt alpha X (J (iota (nativeBishopScaledDiskMobius p a z)))
      (iota∘nativeBishopScaledDiskMobius p a) (nativeBishopS3MobiusHeight p a) z := by
  let f := nativeBishopScaledDiskMobius p a
  let C := nativeCayleyProdMultiplier
    (nativeBishopScaledDiskMobiusComplexDerivative p a (Complex.equivRealProdCLM.symm z))
  have hF : HasFDerivAt f C z := native_bishop_scaled_mobius_hasFDerivAt p a z hz
  have hRot : C domainT=nativeHoferQuarterTurn (C domainS) :=
    (native_cayley_prod_multiplier_columns _).2
  have hU : mfderiv IP IS (iota∘f) z=(mfderiv IP IS iota (f z)).comp C :=
    ((native_hofer_S3_plane_projection_smooth.mdifferentiableAt (by simp)).hasMFDerivAt.comp z
      hF.hasMFDerivAt).mfderiv
  have hA : DifferentiableAt ℝ a₀ (f z) := native_hofer_S3_plane_height_smooth.differentiable (by simp) _
  have hAC : HasFDerivAt (a₀∘f) ((fderiv ℝ a₀ (f z)).comp C) z :=
    HasFDerivAt.comp z hA.hasFDerivAt hF
  have hH : fderiv ℝ (nativeBishopS3MobiusHeight p a) z=(fderiv ℝ a₀ (f z)).comp C :=
    (hAC.sub_const (nativeBishopS3UnitBoundaryTranslation a)).fderiv
  obtain ⟨hS,hT,hJ⟩ := actual_native_CR_rotated_direction_equations alpha X
    native_hofer_S3_standard_is_normalized_Reeb J native_hofer_S3_J_square iota a₀ (f z)
    (native_hofer_S3_affine_actual_CR (f z)) (C domainS)
  rw [←hRot] at hS hT hJ
  change CylindricalCRAt alpha X (J (iota (f z))) (iota∘f) (nativeBishopS3MobiusHeight p a) z
  constructor
  · rw [hH,hU]
    exact hS
  · rw [hH,hU]
    exact hT
  · rw [hU]
    exact hJ

theorem native_bishop_S3_mobius_height_exactly_zero_on_original_boundary {p a : ℝ}
    (hp : |p|<1) (ha : 0<a) {z : P} (hz : z∈nativeRoundBoundary 1) :
    nativeBishopS3MobiusHeight p a z=0 := by
  have hh := (native_bishop_scaled_mobius_true_closed_and_circle hp ha).2.2.1 hz
  change nativeHoferRadiusSq (nativeBishopScaledDiskMobius p a z)=a^2 at hh
  have hB : nativeHoferS3PlaneB (nativeBishopScaledDiskMobius p a z)=1+a^2 := by
    change nativeHoferRadiusSq (nativeBishopScaledDiskMobius p a z)+1=1+a^2
    rw [hh,add_comm]
  simp only [nativeBishopS3MobiusHeight,nativeHoferS3PlaneHeight,hB,nativeBishopS3UnitBoundaryTranslation,sub_self]

def nativeBishopStandardS3MobiusFamily
    (e p : ℕ→ℝ) (he : ∀ n,0<e n) (hE : ∀ n,e n≤1) (hp : ∀ n,|p n|<1) :
    NativeFixedCharacteristicBishopFamily alpha X J 1 iota K where
  projection n := iota∘nativeBishopScaledDiskMobius (p n) (e n)
  height n := nativeBishopS3MobiusHeight (p n) (e n)
  filling n := nativeBishopScaledDiskMobius (p n) (e n)
  boundaryHeight _ := 0
  neighborhood n := nativeBishopDiskMobiusDomain (p n)
  isOpen_neighborhood n := native_bishop_mobius_disk_domain_open (p n)
  roundClosed_subset n := native_bishop_mobius_disk_domain_contains_closed (hp n)
  projection_smooth n := by
    have hU : ContMDiffOn IP IS ∞ iota (univ : Set P) :=
      native_hofer_S3_plane_projection_smooth.contMDiffOn
    exact hU.comp (native_bishop_scaled_mobius_cartesian_smooth _ _).contMDiffOn (mapsTo_univ _ _)
  height_smooth n := by
    have hA : ContDiffOn ℝ ∞ a₀ (univ : Set P) := native_hofer_S3_plane_height_smooth.contDiffOn
    exact (hA.comp (native_bishop_scaled_mobius_cartesian_smooth _ _) (mapsTo_univ _ _)).sub contDiffOn_const
  filling_smooth n := native_bishop_scaled_mobius_cartesian_smooth _ _
  disk_CR n z hz := native_bishop_S3_mobius_actual_shifted_CR _ _ z
    (native_bishop_mobius_disk_domain_contains_closed (hp n)
      (native_hofer_round_disk_subset_closed 1 hz))
  disk_constant_height n z hz := native_bishop_S3_mobius_height_exactly_zero_on_original_boundary (hp n) (he n) hz
  filling_injective n := by
    have hI : InjOn (nativeBishopScaledDiskMobius (p n) (e n)) K :=
      (native_bishop_scaled_mobius_true_closed_and_circle (hp n) (he n)).2.2.2
    exact hI.mono (native_hofer_round_disk_subset_closed 1)
  filling_image n z hz := by
    have h := (native_bishop_scaled_mobius_true_closed_and_circle (hp n) (he n)).1 hz
    change nativeHoferRadiusSq (nativeBishopScaledDiskMobius (p n) (e n) z)≤(e n)^2 at h
    change nativeHoferRadiusSq (nativeBishopScaledDiskMobius (p n) (e n) z)≤(1:ℝ)^2
    exact h.trans ((sq_le_sq₀ (he n).le zero_le_one).mpr (hE n))
  boundary_filling _ _ _ := rfl

theorem native_bishop_S3_mobius_true_actual_family_bounded_Hofer_budget
    (e p : ℕ→ℝ) (he : ∀ n,0<e n) (hE : ∀ n,e n≤1) (hp : ∀ n,|p n|<1) :
    let F := nativeBishopStandardS3MobiusFamily e p he hE hp
    let C := nativeFixedCharacteristicContactArea alpha iota K
    0≤C ∧ ENNReal.ofReal C<(∞:ℝ≥0∞) ∧
      ∀ n,
        let L := nativeDiskSignedBoundaryAction alpha (F.projection n) 1
        let H := actualOpenDomainHoferEnergy alpha (F.projection n) (F.height n) (nativeHoferRoundDisk 1)
        0≤L ∧ |L|≤C ∧ H=ENNReal.ofReal L ∧ H≤ENNReal.ofReal C := by
  let F := nativeBishopStandardS3MobiusFamily e p he hE hp
  exact actual_native_fixed_characteristic_disk_family_hofer_budget alpha native_hofer_S3_standard_alpha_smooth
    X native_hofer_S3_standard_is_normalized_Reeb (fun p v=>J p v)
    (native_horizontal_strict_J_nonnegative alpha J native_hofer_S3_J_strict_positive) iota isOpen_univ
    native_hofer_S3_plane_projection_smooth.contMDiffOn (native_hofer_round_closed_disk_isCompact zero_le_one)
    (subset_univ _) F.projection F.height F.filling F.neighborhood (fun _=>1) F.boundaryHeight
    (fun _=>zero_lt_one) F.isOpen_neighborhood F.roundClosed_subset F.projection_smooth F.height_smooth
    F.filling_smooth F.disk_CR F.disk_constant_height F.filling_injective F.filling_image F.boundary_filling

#print axioms native_bishop_S3_mobius_actual_shifted_CR
#print axioms native_bishop_S3_mobius_height_exactly_zero_on_original_boundary
#print axioms nativeBishopStandardS3MobiusFamily
#print axioms native_bishop_S3_mobius_true_actual_family_bounded_Hofer_budget
end CannasHarness.Smooth.Ch11HoferNativeBubble
