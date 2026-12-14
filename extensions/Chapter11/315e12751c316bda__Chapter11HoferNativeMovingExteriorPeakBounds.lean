import CannasHarness.Chapter11HoferNativeNormalizedExteriorHarmonicPeak
import CannasHarness.Chapter11HoferNativeBishopOriginalOrientedSeamArcAction

/-! The exterior pole follows the actual moving source-circle center.
Its radial offset is exact. At the respective selected scale the
normalized harmonic peak is bounded below on the actual oriented
Cayley arc and has a uniform quantitative tail on the entire closed
original disk. There is deliberately no lower bound on disk depth. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18500000
noncomputable section
open Set Filter Function Metric Topology
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "cx" => Complex.equivRealProdCLM.symm

def nativeHoferMovingExteriorPole (r h : ℝ) (p : P) : ℂ :=
  (((1+h/r : ℝ) : ℂ))*cx p

theorem native_hofer_moving_exterior_pole_norm_and_offset
    {r h : ℝ} (hr : 0<r) (hh : 0<h) {p : P} (hp : p∈nativeRoundBoundary r) :
    ‖nativeHoferMovingExteriorPole r h p‖=r+h ∧
    ‖nativeHoferMovingExteriorPole r h p-cx p‖=h := by
  have hpN : ‖cx p‖=r := native_round_circle_complex_norm hr hp
  have hd : 0<h/r := div_pos hh hr
  have h1 : 0<1+h/r := by linarith
  constructor
  · rw [nativeHoferMovingExteriorPole,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h1,hpN]
    field_simp [hr.ne']
  · have he : nativeHoferMovingExteriorPole r h p-cx p=((h/r:ℝ):ℂ)*cx p := by
      unfold nativeHoferMovingExteriorPole
      push_cast
      ring
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,hpN]
    field_simp [hr.ne']

theorem native_hofer_original_product_and_complex_chord_bounds (y p : P) :
    dist y p≤‖cx y-cx p‖ ∧ ‖cx y-cx p‖≤2*dist y p := by
  rw [dist_eq_norm,←map_sub]
  let x : P := y-p
  change ‖x‖≤‖cx x‖ ∧ ‖cx x‖≤2*‖x‖
  have h := Complex.equivRealProd_apply_le (cx x)
  change ‖Complex.equivRealProdCLM (cx x)‖≤‖cx x‖ at h
  rw [Complex.equivRealProdCLM.apply_symm_apply] at h
  refine ⟨h,?_⟩
  calc
    ‖cx x‖≤|(cx x).re|+|(cx x).im| := Complex.norm_le_abs_re_add_abs_im _
    _ = |x.1|+|x.2| := by rw [Complex.equivRealProdCLM_symm_apply_re,Complex.equivRealProdCLM_symm_apply_im]
    _≤2*‖x‖ := by
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      linarith [le_max_left |x.1| |x.2|,le_max_right |x.1| |x.2|]

theorem native_hofer_moving_exterior_peak_exact_on_original_circle
    {r h : ℝ} (hr : 0<r) (hh : 0<h) {p y : P}
    (hp : p∈nativeRoundBoundary r) (hy : y∈nativeRoundBoundary r) :
    let z := nativeHoferMovingExteriorPole r h p
    nativeHoferExteriorClosedDiskPeak r z y=h^2/‖z-cx y‖^2 := by
  let z := nativeHoferMovingExteriorPole r h p
  obtain ⟨hZ,_⟩ := native_hofer_moving_exterior_pole_norm_and_offset hr hh hp
  have hz : r<‖z‖ := by change r<‖nativeHoferMovingExteriorPole r h p‖; rw [hZ]; linarith
  have hyD : y∈nativeHoferRoundClosedDisk r := (show nativeHoferRadiusSq y=r^2 from hy).le
  change nativeHoferExteriorClosedDiskPeak r z y=h^2/‖z-cx y‖^2
  rw [(native_hofer_exterior_peak_closed_disk_exact_scaled_harmonic_test hr hz).2.2 hyD]
  change nativeHoferExteriorPeakCoefficient r z*nativeHoferExteriorDiskTest z y=_
  rw [native_hofer_exterior_disk_test_exact_ratio,nativeHoferExteriorPeakCoefficient,
    show ‖z‖=r+h from hZ,native_round_circle_complex_norm hr hy,←mul_div_assoc]
  congr 1
  have hDen : (r+h+r)≠0 := by positivity
  field_simp [hDen]
  ring

theorem native_hofer_moving_exterior_peak_lower_on_actual_original_Cayley_arc
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) (q : ℂ) (hq : ‖q‖=1)
    {ε a : ℝ} (hε : 0≤ε) (ha : 0<a) :
    let e := nativeHoferOriginalCayleySeamArc r ρ q
    let z := nativeHoferMovingExteriorPole r (a*ρ) (e 0)
    ∀ y∈e '' Icc (-ε) ε,
       (a/(a+4*ε))^2≤nativeHoferExteriorClosedDiskPeak r z y := by
  let e := nativeHoferOriginalCayleySeamArc r ρ q
  let z := nativeHoferMovingExteriorPole r (a*ρ) (e 0)
  change ∀ y∈e '' Icc (-ε) ε, (a/(a+4*ε))^2≤nativeHoferExteriorClosedDiskPeak r z y
  rintro y ⟨t,ht,rfl⟩
  obtain ⟨_,hRange,hLip,_⟩ := actual_native_bishop_original_Cayley_seam_arc_positive_orientation hr hρ q hq
  have hp : e 0∈nativeRoundBoundary r := hRange (mem_univ _)
  have hy : e t∈nativeRoundBoundary r := hRange (mem_univ _)
  have ht₀ : dist t 0≤ε := by rw [Real.dist_eq,sub_zero,abs_le]; exact ht
  have hChord : ‖cx (e t)-cx (e 0)‖≤4*ε*ρ := by
    calc
      _≤2*dist (e t) (e 0) := (native_hofer_original_product_and_complex_chord_bounds (e t) (e 0)).2
      _≤2*((2*ρ)*dist t 0) := mul_le_mul_of_nonneg_left (hLip t 0) (by norm_num)
      _≤2*((2*ρ)*ε) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht₀ (by positivity)) (by norm_num)
      _=4*ε*ρ := by ring
  have hGap : 0<a*ρ := mul_pos ha hρ
  obtain ⟨hZ,hOff⟩ := native_hofer_moving_exterior_pole_norm_and_offset hr hGap hp
  have hPole : ‖z-cx (e t)‖≤(a+4*ε)*ρ := by
    have hT := dist_triangle z (cx (e 0)) (cx (e t))
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_rev (cx (e 0)) (cx (e t))] at hT
    change ‖z-cx (e 0)‖=a*ρ at hOff
    calc
      _≤‖z-cx (e 0)‖+‖cx (e t)-cx (e 0)‖ := hT
      _≤a*ρ+4*ε*ρ := add_le_add hOff.le hChord
      _=(a+4*ε)*ρ := by ring
  have hZa : ‖z‖=r+a*ρ := hZ
  have hYe := native_round_circle_complex_norm hr hy
  have hLo : a*ρ≤‖z-cx (e t)‖ := by
    have h' := norm_sub_norm_le z (cx (e t))
    rw [hZa,hYe] at h'
    linarith
  have hDen : 0<‖z-cx (e t)‖^2 :=
    sq_pos_of_pos (hGap.trans_le hLo)
  have hSq : ‖z-cx (e t)‖^2≤((a+4*ε)*ρ)^2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hPole
  rw [show nativeHoferExteriorClosedDiskPeak r z (e t)= (a*ρ)^2/‖z-cx (e t)‖^2 from
    native_hofer_moving_exterior_peak_exact_on_original_circle hr hGap hp hy]
  apply (le_div_iff₀ hDen).mpr
  refine (mul_le_mul_of_nonneg_left hSq (sq_nonneg _)).trans_eq ?_
  have hDiv : (a+4*ε)≠0 := by positivity
  field_simp [hDiv]

theorem native_hofer_moving_exterior_peak_tail_on_entire_original_disk
    {r h L : ℝ} (hr : 0<r) (hh : 0<h) (hL : 2≤L) {p y : P}
    (hp : p∈nativeRoundBoundary r) (hy : y∈nativeHoferRoundClosedDisk r)
    (hFar : L*h≤dist y p) :
    nativeHoferExteriorClosedDiskPeak r (nativeHoferMovingExteriorPole r h p) y≤6/L := by
  let z := nativeHoferMovingExteriorPole r h p
  let b := ‖cx y‖
  let d := ‖cx y-cx p‖
  let s := ‖z-cx y‖
  have hb₀ : 0≤b := norm_nonneg _
  have hb : b≤r := (sq_le_sq₀ hb₀ hr.le).mp
    ((native_round_radius_sq_of_prod y) ▸ (show nativeHoferRadiusSq y≤r^2 from hy))
  have hpn : ‖cx p‖=r := native_round_circle_complex_norm hr hp
  obtain ⟨hZ,hOff⟩ := native_hofer_moving_exterior_pole_norm_and_offset hr hh hp
  have hz : r<‖z‖ := by change ‖z‖=r+h at hZ; rw [hZ]; linarith
  have hd : L*h≤d := hFar.trans (native_hofer_original_product_and_complex_chord_bounds y p).1
  have hd₂ : 2*h≤d := (mul_le_mul_of_nonneg_right hL hh.le).trans hd
  have hLd : 0<L := by linarith
  have hHalf : 0<d/2 := by linarith
  have hbRev : r-b≤d := by
    have h' := norm_sub_norm_le (cx p) (cx y)
    rw [hpn,norm_sub_rev] at h'
    exact h'
  have hTri := dist_triangle (cx y) z (cx p)
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_rev (cx y) z,
    show ‖z-cx p‖=h from hOff] at hTri
  have hBase : d/2≤s := by change d≤s+h at hTri; linarith
  have hSq : (d/2)^2≤s^2 := (sq_le_sq₀ hHalf.le (norm_nonneg _)).mpr hBase
  have hs : 0<s^2 := (sq_pos_of_pos hHalf).trans_le hSq
  have hD : 0<2*r+h := by positivity
  have hF : (r+h+b)/(2*r+h)≤1 := (div_le_iff₀ hD).mpr (by linarith)
  have hCore : 0≤h*(r+h-b) := mul_nonneg hh.le (by linarith)
  have hNum : (h/(2*r+h))*((r+h)^2-b^2)≤h*(h+d) := by
    calc
      _=h*(r+h-b)*((r+h+b)/(2*r+h)) := by field_simp [hD.ne']; ring
      _≤h*(r+h-b)*1 := mul_le_mul_of_nonneg_left hF hCore
      _≤h*(h+d) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (by linarith) hh.le
  have hBudget : h*(h+d)≤(6/L)*(d/2)^2 := by
    have hH : h≤d/L := (le_div_iff₀ hLd).mpr (by simpa only [mul_comm L h] using hd)
    calc
      _≤h*(3*d/2) := mul_le_mul_of_nonneg_left (by linarith) hh.le
      _≤(d/L)*(3*d/2) := mul_le_mul_of_nonneg_right hH (by linarith)
      _=(6/L)*(d/2)^2 := by field_simp [hLd.ne']; ring
  change nativeHoferExteriorClosedDiskPeak r z y≤6/L
  rw [(native_hofer_exterior_peak_closed_disk_exact_scaled_harmonic_test hr hz).2.2 hy]
  change nativeHoferExteriorPeakCoefficient r z*nativeHoferExteriorDiskTest z y≤_
  rw [native_hofer_exterior_disk_test_exact_ratio,nativeHoferExteriorPeakCoefficient,
    show ‖z‖=r+h from hZ,show r+h-r=h by ring,show r+h+r=2*r+h by ring,←mul_div_assoc]
  change (h/(2*r+h))*((r+h)^2-b^2)/s^2≤6/L
  exact (div_le_iff₀ hs).mpr
    (hNum.trans (hBudget.trans (mul_le_mul_of_nonneg_left hSq (by positivity))))

#print axioms native_hofer_moving_exterior_pole_norm_and_offset
#print axioms native_hofer_original_product_and_complex_chord_bounds
#print axioms native_hofer_moving_exterior_peak_exact_on_original_circle
#print axioms native_hofer_moving_exterior_peak_lower_on_actual_original_Cayley_arc
#print axioms native_hofer_moving_exterior_peak_tail_on_entire_original_disk
end CannasHarness.Smooth.Ch11HoferNativeBoundary

