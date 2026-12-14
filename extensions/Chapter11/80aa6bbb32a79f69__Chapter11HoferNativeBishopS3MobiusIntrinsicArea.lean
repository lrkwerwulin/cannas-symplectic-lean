import CannasHarness.Chapter11HoferNativeBishopS3MarkedUndoGeometricImages
import CannasHarness.Chapter11HoferNativeCayleyJacobian

/-! An independent true oriented-area calculation on the very same
fixed sphere filling. No boundary-measure result is used in this file. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Function Complex Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11ActualStandardS3Radial Ch11HoferNativeStandardS3 Ch11HoferEnergy Ch11HoferNativeDisk
open Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "CE" => Complex.equivRealProdCLM
local notation "B" => nativeBishopUnitMobius
local notation "α" => actualWeinsteinStandardAlphaS3
local notation "iota" => nativeHoferS3PlaneProjection
local notation "IS" => 𝓘(ℝ,E₃)
local notation "IP" => 𝓘(ℝ,P)

theorem native_bishop_scaled_mobius_true_open_disk_image {p a : ℝ}
    (hp : |p|<1) (ha : 0<a) :
    (nativeBishopScaledDiskMobius p a) '' nativeHoferRoundDisk 1=nativeHoferRoundDisk a := by
  apply Subset.antisymm
  · exact (native_bishop_scaled_mobius_true_closed_and_circle hp ha).2.1.image_subset
  · intro z hz
    let w := (CE).symm z
    let q := w/(a:ℂ)
    have hz' : ‖w‖<a := by
      change nativeHoferRadiusSq z<a^2 at hz
      rw [native_round_radius_sq_of_prod] at hz
      exact (sq_lt_sq₀ (norm_nonneg _) ha.le).mp hz
    have hq : ‖q‖<1 := by
      change ‖w/(a:ℂ)‖<1
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
      exact (div_lt_one ha).mpr hz'
    have hu : |(-p)|<1 := by simpa only [abs_neg] using hp
    have hI := (native_bishop_mobius_closed_and_open_norm hu q hq.le).2.1 hq
    refine ⟨CE (B (-p) q),?_ ,?_⟩
    · change nativeHoferRadiusSq (CE (B (-p) q))<(1:ℝ)^2
      rw [native_round_radius_sq_of_prod,Complex.equivRealProdCLM.symm_apply_apply]
      exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mpr hI
    · change CE ((a:ℂ)*B p ((CE).symm (CE (B (-p) q))))=z
      have hA : (a:ℂ)*q=w := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr ha.ne')
      have hInv : B p (B (-p) q)=q := by
        simpa only [neg_neg] using native_bishop_mobius_true_inverse hu q hq.le
      rw [Complex.equivRealProdCLM.symm_apply_apply,hInv,hA,Complex.equivRealProdCLM.apply_symm_apply]

theorem native_bishop_scaled_mobius_actual_positive_oriented_jacobian {p a : ℝ}
    (hp : |p|<1) (ha : 0<a) (z : P) (hz : z∈nativeHoferRoundClosedDisk 1) :
    (fderiv ℝ (nativeBishopScaledDiskMobius p a) z).det=
      Complex.normSq (nativeBishopScaledDiskMobiusComplexDerivative p a ((CE).symm z)) ∧
    0<(fderiv ℝ (nativeBishopScaledDiskMobius p a) z).det := by
  have hd := native_bishop_mobius_disk_domain_contains_closed hp hz
  have hF := native_bishop_scaled_mobius_hasFDerivAt p a z hd
  have hP : p^2<1 := by
    have h := (sq_lt_sq₀ (abs_nonneg p) zero_le_one).mpr hp
    rwa [sq_abs,one_pow] at h
  have hN : (1:ℂ)-(p:ℂ)^2≠0 := by
    have h : (1:ℝ)-p^2≠0 := (sub_pos.mpr hP).ne'
    have hh := Complex.ofReal_ne_zero.mpr h
    push_cast at hh
    exact hh
  have hA : (a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hC : nativeBishopScaledDiskMobiusComplexDerivative p a ((CE).symm z)≠0 :=
    mul_ne_zero hA (div_ne_zero hN (pow_ne_zero 2 (show nativeCayleyDenom p ((CE).symm z)≠0 from hd)))
  rw [hF.fderiv,native_cayley_prod_multiplier_det]
  exact ⟨rfl,Complex.normSq_pos.mpr hC⟩

def nativeBishopS3ActualFillingSignedArea (a : ℝ) : ℝ :=
  ∫ w in nativeHoferRoundDisk a,Form.eval₂ (Form.exteriorDerivative α) (iota w)
    (mfderiv IP IS iota w domainS) (mfderiv IP IS iota w domainT) ∂volume

theorem native_bishop_S3_true_mobius_signed_action_is_same_filling_area {p a : ℝ}
    (hp : |p|<1) (ha : 0<a) :
    nativeDiskSignedBoundaryAction α (iota∘nativeBishopScaledDiskMobius p a) 1=
      nativeBishopS3ActualFillingSignedArea a := by
  let v := nativeBishopScaledDiskMobius p a
  let K := nativeHoferRoundClosedDisk a
  have hB := native_bishop_scaled_mobius_true_closed_and_circle hp ha
  have hI : InjOn v (nativeHoferRoundDisk 1) := hB.2.2.2.mono (native_hofer_round_disk_subset_closed 1)
  have hS := actual_native_characteristic_disk_signed_action_bound α
    native_hofer_S3_standard_alpha_smooth (iota∘v) iota isOpen_univ
    native_hofer_S3_plane_projection_smooth.contMDiffOn
    (native_hofer_round_closed_disk_isCompact ha.le) (subset_univ _)
    v (native_bishop_mobius_disk_domain_open p) (native_bishop_scaled_mobius_cartesian_smooth p a)
    1 zero_lt_one (native_bishop_mobius_disk_domain_contains_closed hp)
    (show MapsTo v (nativeHoferRoundClosedDisk 1) K from hB.1) hI (fun _ _=>rfl)
  have hdet (z : P) (hz : z∈nativeHoferRoundDisk 1) : 0≤(fderiv ℝ v z).det :=
    (native_bishop_scaled_mobius_actual_positive_oriented_jacobian hp ha z
      (native_hofer_round_disk_subset_closed 1 hz)).2.le
  rw [hS.2 hdet,show v '' nativeHoferRoundDisk 1=nativeHoferRoundDisk a from
    native_bishop_scaled_mobius_true_open_disk_image hp ha]
  apply setIntegral_congr_fun (native_hofer_round_disk_isOpen a).measurableSet
  intro w _
  exact native_actual_characteristic_surface_density α native_hofer_S3_standard_alpha_smooth
    iota isOpen_univ native_hofer_S3_plane_projection_smooth.contMDiffOn w (mem_univ w)

theorem native_bishop_S3_both_actual_rows_signed_action_equal_true_filling_area (n : ℕ) :
    let F := nativeBishopStandardS3ConcreteShrinkingMobiusFamily
    let G := nativeBishopS3ActualZeroParameterRadialRows
    let A := nativeBishopS3ActualFillingSignedArea (nativeBishopS3ShrinkingMobiusRadius n)
    nativeDiskSignedBoundaryAction α (F.projection n) 1=A ∧
      nativeDiskSignedBoundaryAction α (G.projection n) 1=A := by
  have ha := native_bishop_S3_shrinking_mobius_radius_pos n
  exact ⟨native_bishop_S3_true_mobius_signed_action_is_same_filling_area
    (native_bishop_S3_escaping_mobius_parameter_unit_open n).2.2 ha,
    native_bishop_S3_true_mobius_signed_action_is_same_filling_area (p:=0) (by norm_num) ha⟩

#print axioms native_bishop_scaled_mobius_true_open_disk_image
#print axioms native_bishop_scaled_mobius_actual_positive_oriented_jacobian
#print axioms native_bishop_S3_true_mobius_signed_action_is_same_filling_area
#print axioms native_bishop_S3_both_actual_rows_signed_action_equal_true_filling_area
end CannasHarness.Smooth.Ch11HoferNativeBubble
