import CannasHarness.Chapter11HoferNativeCayleyConformalDerivatives

/-! The genuine standard disk Möbius family with arbitrary complex
center and unit phase, not merely the previously fixed real-axis
explicit family. No three-point normalization is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
noncomputable section
open Set Function Complex
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "CE" => Complex.equivRealProdCLM

def nativeHofer61DiskDen (b z : ℂ) : ℂ := 1-star b*z

def nativeHofer61DiskShift (b z : ℂ) : ℂ := (z-b)/nativeHofer61DiskDen b z

def nativeHofer61StandardMobius (b phase z : ℂ) : ℂ := phase*nativeHofer61DiskShift b z

def nativeHofer61MobiusPreimage (b phase q : ℂ) : ℂ := nativeHofer61DiskShift (-b) (star phase*q)

def nativeHofer61CenterGap (b : ℂ) : ℝ := 1-‖b‖^2

def nativeHofer61MobiusMultiplier (b phase z : ℂ) : ℂ :=
  phase*((nativeHofer61CenterGap b:ℂ)/(nativeHofer61DiskDen b z)^2)

theorem native_hofer_61_star_norm_eq (w : ℂ) : ‖star w‖=‖w‖ := by
  rw [Complex.star_def,Complex.norm_conj]

theorem native_hofer_61_star_mul_eq_sq_norm (w : ℂ) :
    star w*w=((‖w‖^2:ℝ):ℂ) := by
  rw [mul_comm (star w) w,Complex.star_def,Complex.mul_conj,Complex.sq_norm]

theorem native_hofer_61_center_gap_pos {b : ℂ} (hb : ‖b‖<1) :
    0<nativeHofer61CenterGap b := by
  unfold nativeHofer61CenterGap
  exact sub_pos.mpr (by simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg b) zero_le_one).mpr hb)

theorem native_hofer_61_true_disk_denom_nonzero {b : ℂ} (hb : ‖b‖<1)
    {z : ℂ} (hz : ‖z‖≤1) : nativeHofer61DiskDen b z≠0 := by
  have h : ‖star b*z‖<1 := by
    rw [norm_mul,native_hofer_61_star_norm_eq]
    exact ((mul_le_mul_of_nonneg_left hz (norm_nonneg b)).trans_eq (mul_one ‖b‖)).trans_lt hb
  intro hD
  change (1:ℂ)-star b*z=0 at hD
  rw [←sub_eq_zero.mp hD,norm_one] at h
  exact (lt_irrefl (1:ℝ)) h

theorem native_hofer_61_true_disk_squared_gap (b z : ℂ) :
    ‖nativeHofer61DiskDen b z‖^2-‖z-b‖^2=nativeHofer61CenterGap b*(1-‖z‖^2) := by
  simp [nativeHofer61DiskDen,nativeHofer61CenterGap,Complex.sq_norm,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]
  ring

theorem native_hofer_61_true_disk_shift_preserves_radius_conditions
    {b : ℂ} (hb : ‖b‖<1) {z : ℂ} (hz : ‖z‖≤1) :
    ‖nativeHofer61DiskShift b z‖≤1 ∧ (‖z‖<1→‖nativeHofer61DiskShift b z‖<1) ∧
      (‖z‖=1→‖nativeHofer61DiskShift b z‖=1) := by
  have hD : 0<‖nativeHofer61DiskDen b z‖ :=
    norm_pos_iff.mpr (native_hofer_61_true_disk_denom_nonzero hb hz)
  have hGap := native_hofer_61_true_disk_squared_gap b z
  have hB := native_hofer_61_center_gap_pos hb
  have hzSq : ‖z‖^2≤1 := by
    simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg z) zero_le_one).mpr hz
  simp only [nativeHofer61DiskShift,norm_div]
  refine ⟨(div_le_one hD).mpr ((sq_le_sq₀ (norm_nonneg _) hD.le).mp ?_),?_,?_⟩
  · linarith only [hGap,mul_nonneg hB.le (sub_nonneg.mpr hzSq)]
  · intro hi
    have hzSq' : ‖z‖^2<1 := by
      simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg z) zero_le_one).mpr hi
    apply (div_lt_one hD).mpr
    apply (sq_lt_sq₀ (norm_nonneg _) hD.le).mp
    linarith only [hGap,mul_pos hB (sub_pos.mpr hzSq')]
  · intro he
    rw [he,one_pow,sub_self,mul_zero,sub_eq_zero] at hGap
    apply (div_eq_iff hD.ne').mpr
    rw [one_mul]
    exact (sq_eq_sq₀ hD.le (norm_nonneg _)).mp hGap |>.symm

theorem native_hofer_61_inverse_point_exact_outer_denominator
    {b : ℂ} (hb : ‖b‖<1) {q : ℂ} (hq : ‖q‖≤1) :
    nativeHofer61DiskDen b (nativeHofer61DiskShift (-b) q)=
      (nativeHofer61CenterGap b:ℂ)/(nativeHofer61DiskDen (-b) q) := by
  have hN : nativeHofer61DiskDen (-b) q≠0 :=
    native_hofer_61_true_disk_denom_nonzero (by simpa only [norm_neg] using hb) hq
  apply (eq_div_iff hN).mpr
  change (1-star b*((q-(-b))/nativeHofer61DiskDen (-b) q))*nativeHofer61DiskDen (-b) q=_
  rw [sub_mul,one_mul,mul_assoc,div_mul_cancel₀ _ hN]
  calc
    _=1-star b*b := by
      simp only [nativeHofer61DiskDen,star_neg,neg_mul]
      ring
    _=_ := by rw [native_hofer_61_star_mul_eq_sq_norm,nativeHofer61CenterGap,Complex.ofReal_sub,Complex.ofReal_one]

theorem native_hofer_61_true_disk_shift_inverse
    {b : ℂ} (hb : ‖b‖<1) {q : ℂ} (hq : ‖q‖≤1) :
    nativeHofer61DiskShift b (nativeHofer61DiskShift (-b) q)=q := by
  let N := nativeHofer61DiskDen (-b) q
  have hb' : ‖-b‖<1 := by simpa only [norm_neg] using hb
  have hN : N≠0 := native_hofer_61_true_disk_denom_nonzero hb' hq
  have hZ := (native_hofer_61_true_disk_shift_preserves_radius_conditions hb' hq).1
  have hD := native_hofer_61_true_disk_denom_nonzero hb hZ
  change (nativeHofer61DiskShift (-b) q-b)/
    nativeHofer61DiskDen b (nativeHofer61DiskShift (-b) q)=q
  apply (div_eq_iff hD).mpr
  rw [native_hofer_61_inverse_point_exact_outer_denominator hb hq]
  change (q-(-b))/N-b=q*((nativeHofer61CenterGap b:ℂ)/N)
  apply mul_right_cancel₀ hN
  rw [sub_mul,div_mul_cancel₀ _ hN,mul_assoc q,div_mul_cancel₀ _ hN]
  rw [nativeHofer61CenterGap,Complex.ofReal_sub,Complex.ofReal_one,←native_hofer_61_star_mul_eq_sq_norm]
  simp only [N,nativeHofer61DiskDen,star_neg,neg_mul]
  ring

private theorem native61_unit_star_inverse {phase : ℂ} (hPhase : ‖phase‖=1) :
    star phase*phase=1 ∧ phase*star phase=1 := by
  have h := native_hofer_61_star_mul_eq_sq_norm phase
  rw [hPhase,one_pow,Complex.ofReal_one] at h
  exact ⟨h,(mul_comm _ _).trans h⟩

theorem native_hofer_61_standard_mobius_both_exact_disk_inverse
    {b phase z : ℂ} (hb : ‖b‖<1) (hPhase : ‖phase‖=1) (hz : ‖z‖≤1) :
    nativeHofer61MobiusPreimage b phase (nativeHofer61StandardMobius b phase z)=z ∧
      nativeHofer61StandardMobius b phase (nativeHofer61MobiusPreimage b phase z)=z := by
  have hPhase' := native61_unit_star_inverse hPhase
  have hz' : ‖star phase*z‖≤1 := by rw [norm_mul,native_hofer_61_star_norm_eq,hPhase,one_mul]; exact hz
  have hb' : ‖-b‖<1 := by simpa only [norm_neg] using hb
  refine ⟨?_,?_⟩
  · unfold nativeHofer61MobiusPreimage nativeHofer61StandardMobius
    rw [←mul_assoc,hPhase'.1,one_mul]
    simpa only [neg_neg] using native_hofer_61_true_disk_shift_inverse hb' hz
  · unfold nativeHofer61StandardMobius nativeHofer61MobiusPreimage
    rw [native_hofer_61_true_disk_shift_inverse hb hz',←mul_assoc,hPhase'.2,one_mul]

theorem native_hofer_61_standard_mobius_true_disk_radial_conditions
    {b phase z : ℂ} (hb : ‖b‖<1) (hPhase : ‖phase‖=1) (hz : ‖z‖≤1) :
    (‖nativeHofer61StandardMobius b phase z‖≤1 ∧
      (‖z‖<1→‖nativeHofer61StandardMobius b phase z‖<1) ∧
      (‖z‖=1→‖nativeHofer61StandardMobius b phase z‖=1)) ∧
    (‖nativeHofer61MobiusPreimage b phase z‖≤1 ∧
      (‖z‖<1→‖nativeHofer61MobiusPreimage b phase z‖<1) ∧
      (‖z‖=1→‖nativeHofer61MobiusPreimage b phase z‖=1)) := by
  have hZ : ‖star phase*z‖=‖z‖ := by rw [norm_mul,native_hofer_61_star_norm_eq,hPhase,one_mul]
  have hb' : ‖-b‖<1 := by simpa only [norm_neg] using hb
  refine ⟨?_,?_⟩
  · simpa only [nativeHofer61StandardMobius,norm_mul,hPhase,one_mul] using
      native_hofer_61_true_disk_shift_preserves_radius_conditions hb hz
  · simpa only [nativeHofer61MobiusPreimage,hZ] using
      native_hofer_61_true_disk_shift_preserves_radius_conditions hb' (hZ.trans_le hz)

theorem native_hofer_61_standard_mobius_complex_actual_derivative
    (b phase z : ℂ) (hz : nativeHofer61DiskDen b z≠0) :
    HasDerivAt (nativeHofer61StandardMobius b phase)
      (nativeHofer61MobiusMultiplier b phase z) z := by
  have hNum := (hasDerivAt_id z).sub_const b
  have hDen : HasDerivAt (nativeHofer61DiskDen b) (-star b) z := by
    have h := (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).const_mul (star b))
    change HasDerivAt (nativeHofer61DiskDen b) (0-star b*1) z at h
    simpa only [mul_one,zero_sub] using h
  have h := (hNum.div hDen hz).const_mul phase
  have hFix : (1:ℂ)*nativeHofer61DiskDen b z-(id z-b)*(-star b) =
      (nativeHofer61CenterGap b:ℂ) := by
    rw [nativeHofer61CenterGap,Complex.ofReal_sub,Complex.ofReal_one,←native_hofer_61_star_mul_eq_sq_norm]
    unfold nativeHofer61DiskDen id
    ring
  rw [hFix] at h
  exact h

theorem native_hofer_61_standard_mobius_derivative_at_true_preimage
    {b phase q : ℂ} (hb : ‖b‖<1) (hPhase : ‖phase‖=1) (hq : ‖q‖<1) :
    let z := nativeHofer61MobiusPreimage b phase q
    let D := nativeHofer61MobiusMultiplier b phase z
    ‖z‖<1 ∧ nativeHofer61StandardMobius b phase z=q ∧
    HasDerivAt (nativeHofer61StandardMobius b phase) D z ∧
    ‖D‖=‖1+star b*(star phase*q)‖^2/nativeHofer61CenterGap b ∧
    (1-‖q‖)^2/nativeHofer61CenterGap b≤‖D‖ := by
  let w := star phase*q
  let z := nativeHofer61MobiusPreimage b phase q
  let D := nativeHofer61MobiusMultiplier b phase z
  let N := nativeHofer61DiskDen (-b) w
  have hW : ‖w‖=‖q‖ := by
    change ‖star phase*q‖=‖q‖
    rw [norm_mul,native_hofer_61_star_norm_eq,hPhase,one_mul]
  have hw : ‖w‖≤1 := by rw [hW]; exact hq.le
  have hz : ‖z‖<1 := (native_hofer_61_standard_mobius_true_disk_radial_conditions hb hPhase hq.le).2.2.1 hq
  have hFb := (native_hofer_61_standard_mobius_both_exact_disk_inverse hb hPhase hq.le).2
  have hb' : ‖-b‖<1 := by simpa only [norm_neg] using hb
  have hN : N≠0 := native_hofer_61_true_disk_denom_nonzero hb' hw
  have hr := native_hofer_61_center_gap_pos hb
  have hD := native_hofer_61_true_disk_denom_nonzero hb hz.le
  have hR : nativeHofer61DiskDen b z=(nativeHofer61CenterGap b:ℂ)/N :=
    native_hofer_61_inverse_point_exact_outer_denominator hb hw
  have hNe : N=1+star b*(star phase*q) := by
    simp only [N,w,nativeHofer61DiskDen,star_neg,neg_mul,sub_neg_eq_add]
  have hNorm : ‖D‖=‖N‖^2/nativeHofer61CenterGap b := by
    unfold D nativeHofer61MobiusMultiplier
    rw [norm_mul,hPhase,one_mul,norm_div,norm_pow,hR,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hr, div_pow]
    field_simp [(norm_pos_iff.mpr hN).ne',hr.ne']
  have hL : 1-‖q‖≤‖N‖ := by
    have he : N-star b*w=(1:ℂ) := by
      change (1-star (-b)*w)-star b*w=_
      simp
    have hS := norm_sub_le N (star b*w)
    rw [he,norm_one,norm_mul,native_hofer_61_star_norm_eq,hW] at hS
    have H : ‖b‖*‖q‖≤‖q‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hb.le (norm_nonneg q)
    linarith only [hS,H]
  have hNorm' : ‖D‖=‖1+star b*(star phase*q)‖^2/nativeHofer61CenterGap b := by
    rw [←hNe]
    exact hNorm
  refine ⟨hz,hFb,native_hofer_61_standard_mobius_complex_actual_derivative _ _ _ hD,
    hNorm',?_⟩
  rw [hNorm]
  exact div_le_div_of_nonneg_right ((sq_le_sq₀ (sub_nonneg.mpr hq.le) (norm_nonneg N)).mpr hL) hr.le

#print axioms native_hofer_61_true_disk_squared_gap
#print axioms native_hofer_61_inverse_point_exact_outer_denominator
#print axioms native_hofer_61_standard_mobius_both_exact_disk_inverse
#print axioms native_hofer_61_standard_mobius_true_disk_radial_conditions
#print axioms native_hofer_61_standard_mobius_derivative_at_true_preimage
end CannasHarness.Smooth.Ch11HoferNativeBubble
