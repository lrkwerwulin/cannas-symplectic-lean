import CannasHarness.Chapter11HoferNativeExteriorKernelRadialApproach
import CannasHarness.Chapter11HoferNativeBishopAngleStieltjesActualCircleAtom

/-! A bounded continuous test on the actual source plane. On the whole
original closed disk it is precisely a positive scaling of the
already verified smooth exterior-pole harmonic function. It is one
at the genuine radial boundary point and goes to zero uniformly
away from that point on the whole closed disk. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17500000
set_option synthInstance.maxHeartbeats 1200000
noncomputable section
open Set Filter Function Metric Topology
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "cx" => Complex.equivRealProdCLM.symm

def nativeHoferExteriorPeakCoefficient (r : ℝ) (z : ℂ) : ℝ := (‖z‖-r)/(‖z‖+r)

def nativeHoferExteriorClosedDiskPeak (r : ℝ) (z : ℂ) (y : P) : ℝ :=
  max 0 (min 1 (nativeHoferExteriorPeakCoefficient r z*
    ((‖z‖^2-‖cx y‖^2)/max ((‖z‖-r)^2) (‖z-cx y‖^2))))

theorem native_hofer_exterior_peak_closed_disk_exact_scaled_harmonic_test
    {r : ℝ} (hr : 0<r) {z : ℂ} (hz : r<‖z‖) :
    Continuous (nativeHoferExteriorClosedDiskPeak r z) ∧
    (∀ y,0≤nativeHoferExteriorClosedDiskPeak r z y ∧ nativeHoferExteriorClosedDiskPeak r z y≤1) ∧
    EqOn (nativeHoferExteriorClosedDiskPeak r z)
      (fun y=>nativeHoferExteriorPeakCoefficient r z*nativeHoferExteriorDiskTest z y)
      (nativeHoferRoundClosedDisk r) := by
  let a := ‖z‖
  let c := nativeHoferExteriorPeakCoefficient r z
  have hGap : 0<a-r := sub_pos.mpr hz
  have ha : 0<a := hr.trans hz
  have hSum : 0<a+r := add_pos ha hr
  have hc : 0<c := div_pos hGap hSum
  have hN : Continuous (fun y : P=>a^2-‖cx y‖^2) :=
    continuous_const.sub (Complex.equivRealProdCLM.symm.continuous.norm.pow 2)
  have hD : Continuous (fun y : P=>max ((a-r)^2) (‖z-cx y‖^2)) :=
    continuous_const.max ((continuous_const.sub Complex.equivRealProdCLM.symm.continuous).norm.pow 2)
  have hD₀ (y : P) : max ((a-r)^2) (‖z-cx y‖^2)≠0 :=
    ((sq_pos_of_pos hGap).trans_le (le_max_left _ _)).ne'
  refine ⟨continuous_const.max (continuous_const.min (continuous_const.mul (hN.div hD hD₀))),
    fun _=>⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩,?_⟩
  intro y hy
  let b := ‖cx y‖
  have hB : b≤r := (sq_le_sq₀ (norm_nonneg _) hr.le).mp
    ((native_round_radius_sq_of_prod y) ▸ (show nativeHoferRadiusSq y≤r^2 from hy))
  have hAB : 0<a-b := sub_pos.mpr (hB.trans_lt hz)
  have hRev : a-b≤‖z-cx y‖ := norm_sub_norm_le _ _
  have hSq : (a-b)^2≤‖z-cx y‖^2 := (sq_le_sq₀ hAB.le (norm_nonneg _)).mpr hRev
  have hSafe : (a-r)^2≤‖z-cx y‖^2 :=
    ((sq_le_sq₀ hGap.le hAB.le).mpr (by linarith)).trans hSq
  have hDen : 0<‖z-cx y‖^2 := (sq_pos_of_pos hAB).trans_le hSq
  have hFr : 0≤(a+b)/(a-b) := div_nonneg (add_nonneg ha.le (norm_nonneg _)) hAB.le
  have hRb : nativeHoferExteriorDiskTest z y≤(a+b)/(a-b) := by
    rw [native_hofer_exterior_disk_test_exact_ratio]
    change (a^2-b^2)/‖z-cx y‖^2≤(a+b)/(a-b)
    refine (div_le_iff₀ hDen).mpr ?_
    calc
      _=((a+b)/(a-b))*(a-b)^2 := by field_simp [hAB.ne']; ring
      _≤_ := mul_le_mul_of_nonneg_left hSq hFr
  have hRatio : (a+b)/(a-b)≤(a+r)/(a-r) := by
    apply (div_le_div_iff₀ hAB hGap).mpr
    nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr hB)]
  have hOne : c*((a+r)/(a-r))=1 := by
    change ((a-r)/(a+r))*((a+r)/(a-r))=1
    field_simp [hGap.ne',hSum.ne']
  have hUpper : c*nativeHoferExteriorDiskTest z y≤1 :=
    (mul_le_mul_of_nonneg_left (hRb.trans hRatio) hc.le).trans_eq hOne
  have hLower : 0≤c*nativeHoferExteriorDiskTest z y :=
    mul_nonneg hc.le (native_hofer_exterior_disk_test_positive_on_closed_disk hr hz hy).le
  change max 0 (min 1 (c*((a^2-b^2)/max ((a-r)^2) (‖z-cx y‖^2))))=_
  rw [max_eq_right hSafe,←show nativeHoferExteriorDiskTest z y=(a^2-b^2)/‖z-cx y‖^2
    from native_hofer_exterior_disk_test_exact_ratio z y,min_eq_right hUpper,max_eq_right hLower]

theorem native_hofer_exterior_radial_peak_is_one_at_boundary_point
    {r : ℝ} (hr : 0<r) {p : P} (hp : p∈nativeRoundBoundary r) (n : ℕ) :
    nativeHoferExteriorClosedDiskPeak r (nativeHoferExteriorRadialPole p n) p=1 := by
  let z := nativeHoferExteriorRadialPole p n
  let t : ℝ := 1+((n:ℝ)+1)⁻¹
  have hz : r<‖z‖ := native_hofer_exterior_radial_pole_is_strictly_outside hr hp n
  have hP : ‖cx p‖=r := native_round_circle_complex_norm hr hp
  have ht : 0<t-1 := by dsimp [t]; linarith [inv_pos.mpr (show 0<(n:ℝ)+1 by positivity)]
  have ht0 : 0<t := by linarith
  have hzN : ‖z‖=t*r := by
    change ‖((t:ℝ):ℂ)*cx p‖=_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0,hP]
  have hDiff : ‖z-cx p‖=‖z‖-r := by
    have he : z-cx p=((t-1:ℝ):ℂ)*cx p := by
      change ((t:ℝ):ℂ)*cx p-cx p=_
      push_cast
      ring
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,hP,hzN]
    ring
  have hD : p∈nativeHoferRoundClosedDisk r := (show nativeHoferRadiusSq p=r^2 from hp).le
  have hA := (native_hofer_exterior_peak_closed_disk_exact_scaled_harmonic_test hr hz).2.2 hD
  change nativeHoferExteriorClosedDiskPeak r z p=1
  rw [hA]
  change nativeHoferExteriorPeakCoefficient r z*nativeHoferExteriorDiskTest z p=1
  rw [native_hofer_exterior_disk_test_exact_ratio,hP,hDiff,nativeHoferExteriorPeakCoefficient]
  have hh : 0<‖z‖+r := add_pos (hr.trans hz) hr
  field_simp [hh.ne',(sub_pos.mpr hz).ne']; ring

theorem native_hofer_exterior_radial_peak_uniform_off_point_on_closed_disk
    {r : ℝ} (hr : 0<r) {p : P} (hp : p∈nativeRoundBoundary r)
    {δ η : ℝ} (hδ : 0<δ) (hη : 0<η) :
    ∀ᶠ n in atTop,∀ y∈nativeHoferRoundClosedDisk r,δ≤dist y p→
      nativeHoferExteriorClosedDiskPeak r (nativeHoferExteriorRadialPole p n) y≤η := by
  let z := cx p
  let Z := nativeHoferExteriorRadialPole p
  let c := fun n=>nativeHoferExteriorPeakCoefficient r (Z n)
  have hz := native_hofer_exterior_radial_pole_tendsto_actual_boundary p
  have hP : ‖z‖=r := native_round_circle_complex_norm hr hp
  have hNorm : Tendsto (fun n=>‖Z n‖) atTop (𝓝 r) := hP ▸ hz.norm
  have hC : Tendsto c atTop (𝓝 0) := by
    have ht := ((hNorm.sub_const r).div (hNorm.add_const r) (add_pos hr hr).ne')
    change Tendsto (fun n=>(‖Z n‖-r)/(‖Z n‖+r)) atTop (𝓝 ((r-r)/(r+r))) at ht
    rw [sub_self,zero_div] at ht
    exact ht
  have hAmp : Tendsto (fun n=>c n*‖Z n‖^2) atTop (𝓝 0) := by
    simpa only [zero_mul] using hC.mul (hNorm.pow 2)
  have hClose : ∀ᶠ n in atTop,‖Z n-z‖<δ/2 :=
    (Metric.tendsto_nhds.mp hz (δ/2) (half_pos hδ)).mono
      (fun _ hn=>by simpa only [dist_eq_norm] using hn)
  have hSmall : ∀ᶠ n in atTop,c n*‖Z n‖^2<η*(δ/2)^2 :=
    hAmp.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hClose,hSmall] with n hn hNum
  intro y hy hOff
  have hzN : r<‖Z n‖ := native_hofer_exterior_radial_pole_is_strictly_outside hr hp n
  have hc : 0≤c n := (div_pos (sub_pos.mpr hzN) (add_pos (hr.trans hzN) hr)).le
  have hProd : dist y p≤‖cx y-z‖ := by
    rw [dist_eq_norm]
    have h := Complex.equivRealProd_apply_le (cx y-z)
    change ‖Complex.equivRealProdCLM (cx y-cx p)‖≤‖cx y-z‖ at h
    rwa [map_sub,Complex.equivRealProdCLM.apply_symm_apply,Complex.equivRealProdCLM.apply_symm_apply] at h
  have hTri := (dist_triangle (cx y) (Z n) z)
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_rev (cx y) (Z n)] at hTri
  have hGap : δ/2≤‖Z n-cx y‖ := by linarith [hOff.trans hProd]
  have hSq := (sq_le_sq₀ (half_pos hδ).le (norm_nonneg _)).mpr hGap
  have hDen : 0<‖Z n-cx y‖^2 := (sq_pos_of_pos (half_pos hδ)).trans_le hSq
  rw [(native_hofer_exterior_peak_closed_disk_exact_scaled_harmonic_test hr hzN).2.2 hy]
  change c n*nativeHoferExteriorDiskTest (Z n) y≤η
  rw [native_hofer_exterior_disk_test_exact_ratio]
  rw [←mul_div_assoc]
  apply (div_le_iff₀ hDen).mpr
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hc).trans
    (hNum.le.trans (mul_le_mul_of_nonneg_left hSq hη.le))

#print axioms native_hofer_exterior_peak_closed_disk_exact_scaled_harmonic_test
#print axioms native_hofer_exterior_radial_peak_is_one_at_boundary_point
#print axioms native_hofer_exterior_radial_peak_uniform_off_point_on_closed_disk
end CannasHarness.Smooth.Ch11HoferNativeBoundary

