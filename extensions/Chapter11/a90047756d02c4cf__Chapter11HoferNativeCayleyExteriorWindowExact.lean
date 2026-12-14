import CannasHarness.Chapter11HoferNativeNormalizedExteriorHarmonicPeak
import CannasHarness.Chapter11HoferNativeBishopCayleyOriginalHorizontalArea

/-! A literal boundary-window weight at the actual Cayley scale.
It is an affine rescaling of the already verified exterior-pole
harmonic function on the true original disk, including at the
omitted antipode. No strip or periodic cylindrical parametrization. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18500000
noncomputable section
open Set Complex Filter Function Metric Topology
open scoped Topology ContDiff
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "CE" => Complex.equivRealProdCLM
local notation "cx" => Complex.equivRealProdCLM.symm

def nativeHoferCayleyHarmonicWindow (R : ℝ) (z : P) : ℝ :=
  (((R:ℂ)/((R:ℂ)-cx z)).re)

theorem native_hofer_cayley_harmonic_window_ratio (R : ℝ) (z : P) :
    nativeHoferCayleyHarmonicWindow R z=R*(R-z.1)/((R-z.1)^2+z.2^2) := by
  have hRe : (cx z).re=z.1 := rfl
  have hIm : (cx z).im=z.2 := rfl
  simp only [nativeHoferCayleyHarmonicWindow, Complex.div_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im, hRe, hIm, zero_sub, zero_mul,
    zero_div, add_zero, Complex.normSq_apply]
  congr 1
  ring

theorem native_hofer_cayley_harmonic_window_bounds {R : ℝ} (hR : 0<R)
    (z : P) (hz : z.1≤0) :
    0≤nativeHoferCayleyHarmonicWindow R z ∧ nativeHoferCayleyHarmonicWindow R z≤1 := by
  have hS : 0<R-z.1 := by linarith
  have hD : 0<(R-z.1)^2+z.2^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hS) (sq_nonneg _)
  rw [native_hofer_cayley_harmonic_window_ratio]
  exact ⟨div_nonneg (mul_nonneg hR.le hS.le) hD.le, (div_le_iff₀ hD).mpr <| by
    rw [one_mul]
    nlinarith only [mul_nonneg (neg_nonneg.mpr hz) hS.le, sq_nonneg z.2]⟩

theorem native_hofer_cayley_harmonic_window_seam (R t : ℝ) :
    nativeHoferCayleyHarmonicWindow R ((0,t):P)=R^2/(R^2+t^2) := by
  rw [native_hofer_cayley_harmonic_window_ratio]
  simp [pow_two]

def nativeHoferCayleyWindowExteriorPole (r ρ : ℝ) (q : ℂ) (R : ℝ) : ℂ :=
  let k := nativeCayleyScale r ρ*R
  (q*(r:ℂ))*((1+k)/(1-k):ℝ)

def nativeHoferOriginalCayleyHarmonicWindow (r ρ : ℝ) (q : ℂ) (R : ℝ) (y : P) : ℝ :=
  let k := nativeCayleyScale r ρ*R
  (nativeHoferExteriorClosedDiskPeak r (nativeHoferCayleyWindowExteriorPole r ρ q R) y-k^2)/(1-k^2)

def nativeHoferOriginalCayleyWindowSmooth (r ρ : ℝ) (q : ℂ) (R : ℝ) (y : P) : ℝ :=
  let k := nativeCayleyScale r ρ*R
  (k*nativeHoferExteriorDiskTest (nativeHoferCayleyWindowExteriorPole r ρ q R) y-k^2)/(1-k^2)

private theorem native_hofer_cayley_window_complex_affine
    (a c R w : ℂ) (ha : a≠0) (hc : c≠0) (hk : 1-c*R≠0) (hw : 1-c*w≠0)
    (hRw : R-w≠0) :
    let p := a*((1+c*R)/(1-c*R))
    let v := a*((1+c*w)/(1-c*w))
    (c*R)*((p+v)/(p-v))=(c*R)^2+(1-(c*R)^2)*(R/(R-w)) := by
  let l := a/((1-c*R)*(1-c*w))
  have hL : l≠0 := div_ne_zero ha (mul_ne_zero hk hw)
  have he₁ : a*((1+c*R)/(1-c*R))+a*((1+c*w)/(1-c*w)) =
      l*(2*(1-c^2*R*w)) := by
    dsimp only [l]
    field_simp [hk,hw]
    ring
  have he₂ : a*((1+c*R)/(1-c*R))-a*((1+c*w)/(1-c*w)) =
      l*(2*c*(R-w)) := by
    dsimp only [l]
    field_simp [hk,hw]
    ring
  dsimp only
  rw [he₁,he₂]
  field_simp [hL,hc,hRw]
  ring

private theorem native_hofer_cayley_window_pole_norm
    {r ρ R : ℝ} (hr : 0<r) (hρ : 0<ρ) (hR : 0<R) {q : ℂ} (hq : ‖q‖=1)
    (hSmall : nativeCayleyScale r ρ*R<1) :
    let p := nativeHoferCayleyWindowExteriorPole r ρ q R
    r<‖p‖ ∧ nativeHoferExteriorPeakCoefficient r p=nativeCayleyScale r ρ*R := by
  let k := nativeCayleyScale r ρ*R
  have hk : 0<k := mul_pos (native_cayley_scale_pos hr hρ) hR
  have hd : 0<1-k := sub_pos.mpr hSmall
  have hf : 0<(1+k)/(1-k) := div_pos (by linarith) hd
  let p := nativeHoferCayleyWindowExteriorPole r ρ q R
  have hp : ‖p‖=r*((1+k)/(1-k)) := by
    change ‖(q*(r:ℂ))*(((1+k)/(1-k):ℝ):ℂ)‖=_
    rw [norm_mul,norm_mul,hq,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hf]
  have hF : 1<(1+k)/(1-k) := (lt_div_iff₀ hd).mpr (by linarith)
  have hpR : r<‖p‖ := by rw [hp]; nlinarith only [mul_pos hr (sub_pos.mpr hF)]
  refine ⟨hpR,?_⟩
  change (‖p‖-r)/(‖p‖+r)=k
  apply (div_eq_iff (add_pos (hr.trans hpR) hr).ne').mpr
  rw [hp]
  field_simp [hd.ne']
  ring

theorem native_hofer_original_cayley_window_continuous_harmonic_data
    {r ρ R : ℝ} (hr : 0<r) (hρ : 0<ρ) (hR : 0<R) {q : ℂ} (hq : ‖q‖=1)
    (hSmall : nativeCayleyScale r ρ*R<1) :
    let p := nativeHoferCayleyWindowExteriorPole r ρ q R
    let U := nativeHoferExteriorPoleDomain p
    let f := nativeHoferOriginalCayleyHarmonicWindow r ρ q R
    let w := nativeHoferOriginalCayleyWindowSmooth r ρ q R
    Continuous f ∧ EqOn f w (nativeHoferRoundClosedDisk r) ∧ IsOpen U ∧
      nativeHoferRoundClosedDisk r⊆U ∧ ContDiffOn ℝ ∞ w U ∧
      (∀ x∈nativeHoferRoundDisk r,nativeCylinderLaplacian w x=0) := by
  let p := nativeHoferCayleyWindowExteriorPole r ρ q R
  let U := nativeHoferExteriorPoleDomain p
  let k := nativeCayleyScale r ρ*R
  obtain ⟨hp,hpK⟩ := native_hofer_cayley_window_pole_norm hr hρ hR hq hSmall
  obtain ⟨hv,_hBound,hEq⟩ := native_hofer_exterior_peak_closed_disk_exact_scaled_harmonic_test hr hp
  let w := nativeHoferOriginalCayleyWindowSmooth r ρ q R
  have hU := native_hofer_exterior_pole_domain_open p
  have hSub := native_hofer_exterior_pole_avoids_closed_disk hr hp
  have hs := native_hofer_exterior_disk_test_smooth p
  refine ⟨(hv.sub continuous_const).div_const _,fun x hx=>?_,hU,hSub,
    ((contDiffOn_const.mul hs).sub contDiffOn_const).div contDiffOn_const (fun _ _=>?_),
    ?_⟩
  · change (nativeHoferExteriorClosedDiskPeak r p x-k^2)/(1-k^2)=
      (k*nativeHoferExteriorDiskTest p x-k^2)/(1-k^2)
    rw [hEq hx,hpK]
  · have hk : 0<k := mul_pos (native_cayley_scale_pos hr hρ) hR
    simpa only [one_pow] using (sub_pos.mpr ((sq_lt_sq₀ hk.le zero_le_one).mpr hSmall)).ne'
  · intro x hx
    let g := nativeHoferExteriorDiskTest p
    have hxU := hSub (native_hofer_round_disk_subset_closed r hx)
    have he : w=fun y=>(k/(1-k^2))*g y+(0:ℝ)*g y+(-(k^2)/(1-k^2)) := by
      funext y
      change (k*g y-k^2)/(1-k^2)=_
      rw [sub_div,neg_div]
      ring
    change nativeCylinderLaplacian w x=0
    rw [he,native_hofer_actual_laplacian_linear g g _ _ _ hU hs hs x hxU,
      native_hofer_exterior_disk_test_true_laplacian_zero p x hxU]
    simp

theorem native_hofer_original_cayley_window_exact_pullback
    {r ρ R : ℝ} (hr : 0<r) (hρ : 0<ρ) (hR : 0<R) {q : ℂ} (hq : ‖q‖=1)
    (hSmall : nativeCayleyScale r ρ*R<1) (z : P) (hz : z.1≤0) :
    nativeHoferOriginalCayleyHarmonicWindow r ρ q R (nativeCayleyDiskChart r ρ q z)=
      nativeHoferCayleyHarmonicWindow R z := by
  let c := nativeCayleyScale r ρ
  let k := c*R
  let T := nativeCayleyDiskChart r ρ q
  let a := q*(r:ℂ)
  let p := nativeHoferCayleyWindowExteriorPole r ρ q R
  have hc : 0<c := native_cayley_scale_pos hr hρ
  have hk : 0<k := mul_pos hc hR
  have hd : 0<1-k := sub_pos.mpr hSmall
  have hDD : 1-k^2≠0 := by
    simpa only [one_pow] using (sub_pos.mpr ((sq_lt_sq₀ hk.le zero_le_one).mpr hSmall)).ne'
  have hq0 : q≠0 := by intro he; rw [he,norm_zero] at hq; norm_num at hq
  have ha : a≠0 := mul_ne_zero hq0 (Complex.ofReal_ne_zero.mpr hr.ne')
  have hκ : (1:ℂ)-(c:ℂ)*(R:ℂ)≠0 := by
    exact_mod_cast hd.ne'
  have hw : (1:ℂ)-(c:ℂ)*cx z≠0 := native_cayley_denominator_ne_zero hc.le (show (cx z).re≤0 from hz)
  have hRw : ((R:ℂ)-cx z)≠0 := by
    intro he
    have h := congrArg Complex.re he
    change R-z.1=0 at h
    linarith
  have hp : p=a*((1+(c:ℂ)*(R:ℂ))/(1-(c:ℂ)*(R:ℂ))) := by
    simp only [p,nativeHoferCayleyWindowExteriorPole,c,Complex.ofReal_div,Complex.ofReal_add,
      Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul,a]
  have hT : cx (T z)=a*((1+(c:ℂ)*cx z)/(1-(c:ℂ)*cx z)) := by
    change cx (CE (a*((1+(c:ℂ)*cx z)/(1-(c:ℂ)*cx z))))=_
    exact Complex.equivRealProdCLM.symm_apply_apply _
  have hDisk : T z∈nativeHoferRoundClosedDisk r := by
    rcases lt_or_eq_of_le hz with hlt|heq
    · exact native_hofer_round_disk_subset_closed r
        ((native_cayley_cartesian_bijective_open hr hρ q hq).mapsTo hlt)
    · exact (show nativeHoferRadiusSq (T z)=r^2 from
        ((native_cayley_cartesian_bijective_boundary hr hρ q hq).mapsTo heq).1).le
  have hRe := congrArg Complex.re
    (native_hofer_cayley_window_complex_affine a (c:ℂ) (R:ℂ) (cx z) ha
      (Complex.ofReal_ne_zero.mpr hc.ne') hκ hw hRw)
  change (((c:ℂ)*(R:ℂ))*(((a*((1+(c:ℂ)*(R:ℂ))/(1-(c:ℂ)*(R:ℂ))))+
    (a*((1+(c:ℂ)*cx z)/(1-(c:ℂ)*cx z))))/
    ((a*((1+(c:ℂ)*(R:ℂ))/(1-(c:ℂ)*(R:ℂ))))-
    (a*((1+(c:ℂ)*cx z)/(1-(c:ℂ)*cx z)))))).re=
    (((c:ℂ)*(R:ℂ))^2+(1-((c:ℂ)*(R:ℂ))^2)*((R:ℂ)/((R:ℂ)-cx z))).re at hRe
  rw [←hp,←hT,←Complex.ofReal_mul,←Complex.ofReal_pow,
    ←Complex.ofReal_one,←Complex.ofReal_sub] at hRe
  have hGood : k*nativeHoferExteriorDiskTest p (T z)=k^2+(1-k^2)*nativeHoferCayleyHarmonicWindow R z := by
    change k*((p+cx (T z))/(p-cx (T z))).re=k^2+(1-k^2)*nativeHoferCayleyHarmonicWindow R z
    simpa only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      nativeHoferCayleyHarmonicWindow,k] using hRe
  have hEq := (native_hofer_original_cayley_window_continuous_harmonic_data hr hρ hR hq hSmall).2.1 hDisk
  change nativeHoferOriginalCayleyHarmonicWindow r ρ q R (T z)=nativeHoferCayleyHarmonicWindow R z
  rw [hEq]
  change (k*nativeHoferExteriorDiskTest p (T z)-k^2)/(1-k^2)=nativeHoferCayleyHarmonicWindow R z
  apply (div_eq_iff hDD).mpr
  rw [hGood]
  ring

#print axioms native_hofer_cayley_harmonic_window_bounds
#print axioms native_hofer_cayley_harmonic_window_seam
#print axioms native_hofer_original_cayley_window_continuous_harmonic_data
#print axioms native_hofer_original_cayley_window_exact_pullback
end CannasHarness.Smooth.Ch11HoferNativeBoundary
