import CannasHarness.Chapter11HoferNativeRoundDiskBoundaryDistance

/-! A genuine fractional linear disk automorphism fixing 1,
obtained by a positive real affine map in the right-half-plane
Cayley coordinate, but defined by a nonsingular homogeneous
formula on the entire actual closed disk. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13500000
noncomputable section
open Set Function Topology Complex
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble

def nativeHofer76RightCayley (z : ℂ) : ℂ := (1+z)/(1-z)
def nativeHofer76CayleyPositiveAffine (d β : ℝ) (z : ℂ) : ℂ :=
  (d:ℂ)*(1+z)+(β:ℂ)*Complex.I*(1-z)
def nativeHofer76CayleyDiskNum (d β : ℝ) (z : ℂ) : ℂ :=
  nativeHofer76CayleyPositiveAffine d β z-(1-z)
def nativeHofer76CayleyDiskDen (d β : ℝ) (z : ℂ) : ℂ :=
  nativeHofer76CayleyPositiveAffine d β z+(1-z)
def nativeHofer76CayleyDiskAut (d β : ℝ) (z : ℂ) : ℂ :=
  nativeHofer76CayleyDiskNum d β z/nativeHofer76CayleyDiskDen d β z

theorem native_hofer_76_actual_cayley_aut_linear_fractional (d β : ℝ) (z : ℂ) :
    let c : ℂ := (d:ℂ)-(β:ℂ)*Complex.I-1
    let e : ℂ := (d:ℂ)+(β:ℂ)*Complex.I+1
    let a : ℂ := (d:ℂ)-(β:ℂ)*Complex.I+1
    let b : ℂ := (d:ℂ)+(β:ℂ)*Complex.I-1
    nativeHofer76CayleyDiskNum d β z=a*z+b ∧ nativeHofer76CayleyDiskDen d β z=c*z+e ∧
      a*e-b*c=4*(d:ℂ) := by
  dsimp [nativeHofer76CayleyDiskNum,nativeHofer76CayleyDiskDen,nativeHofer76CayleyPositiveAffine]
  exact ⟨by ring,by ring,by ring⟩

theorem native_hofer_76_cayley_aut_exact_normSq_difference (d β : ℝ) (z : ℂ) :
    Complex.normSq (nativeHofer76CayleyDiskDen d β z)-Complex.normSq (nativeHofer76CayleyDiskNum d β z)=
      4*d*(1-Complex.normSq z) := by
  rw [nativeHofer76CayleyDiskDen,nativeHofer76CayleyDiskNum,
    Complex.normSq_add (nativeHofer76CayleyPositiveAffine d β z) (1-z),
    Complex.normSq_sub (nativeHofer76CayleyPositiveAffine d β z) (1-z)]
  have hRe : (nativeHofer76CayleyPositiveAffine d β z * (starRingEnd ℂ) (1-z)).re=d*(1-Complex.normSq z) := by
    simp [nativeHofer76CayleyPositiveAffine,Complex.normSq_apply,
      Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
    ring
  rw [hRe]
  ring

theorem native_hofer_76_cayley_aut_den_nonzero_closed_disk {d : ℝ} (hd : 0<d) (β : ℝ)
    {z : ℂ} (hz : Complex.normSq z≤1) : nativeHofer76CayleyDiskDen d β z≠0 := by
  intro hD
  have hGap := native_hofer_76_cayley_aut_exact_normSq_difference d β z
  rw [hD,Complex.normSq_zero,zero_sub] at hGap
  have hNon : 0≤4*d*(1-Complex.normSq z) := mul_nonneg (mul_nonneg (by norm_num) hd.le) (sub_nonneg.mpr hz)
  have hN : nativeHofer76CayleyDiskNum d β z=0 :=
    Complex.normSq_eq_zero.mp (le_antisymm (by linarith only [hGap,hNon]) (Complex.normSq_nonneg _))
  have hW : (2:ℂ)*(1-z)=0 := by
    change nativeHofer76CayleyPositiveAffine d β z+(1-z)=0 at hD
    change nativeHofer76CayleyPositiveAffine d β z-(1-z)=0 at hN
    linear_combination hD-hN
  have hz₁ : z=1 := (sub_eq_zero.mp ((mul_eq_zero.mp hW).resolve_left two_ne_zero)).symm
  subst z
  have hd' : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
  have hAt : nativeHofer76CayleyDiskDen d β 1=(d:ℂ)*2 := by
    simp [nativeHofer76CayleyDiskDen,nativeHofer76CayleyPositiveAffine,one_add_one_eq_two]
  exact (mul_ne_zero hd' two_ne_zero) (hAt.symm.trans hD)

theorem native_hofer_76_cayley_aut_closed_open_boundary_exact {d : ℝ} (hd : 0<d) (β : ℝ)
    {z : ℂ} (hz : Complex.normSq z≤1) :
    Complex.normSq (nativeHofer76CayleyDiskAut d β z)≤1 ∧
      (Complex.normSq z<1→Complex.normSq (nativeHofer76CayleyDiskAut d β z)<1) ∧
      (Complex.normSq z=1→Complex.normSq (nativeHofer76CayleyDiskAut d β z)=1) := by
  have hD := native_hofer_76_cayley_aut_den_nonzero_closed_disk hd β hz
  have hDp : 0<Complex.normSq (nativeHofer76CayleyDiskDen d β z) := Complex.normSq_pos.mpr hD
  have hGap := native_hofer_76_cayley_aut_exact_normSq_difference d β z
  simp only [nativeHofer76CayleyDiskAut,Complex.normSq_div]
  have hdp : 0<4*d := mul_pos (by norm_num) hd
  refine ⟨(div_le_one hDp).mpr (by linarith only [hGap,mul_nonneg hdp.le (sub_nonneg.mpr hz)]),?_,?_⟩
  · intro hlt
    exact (div_lt_one hDp).mpr (by linarith only [hGap,mul_pos hdp (sub_pos.mpr hlt)])
  · intro he
    apply (div_eq_iff hDp.ne').mpr
    rw [he,sub_self,mul_zero] at hGap
    simpa only [one_mul] using (sub_eq_zero.mp hGap).symm

theorem native_hofer_76_cayley_aut_fixes_true_pole {d : ℝ} (hd : 0<d) (β : ℝ) :
    nativeHofer76CayleyDiskAut d β 1=1 := by
  have hD : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
  simp [nativeHofer76CayleyDiskAut,nativeHofer76CayleyDiskNum,nativeHofer76CayleyDiskDen,
    nativeHofer76CayleyPositiveAffine,hD]

theorem native_hofer_76_cayley_aut_away_from_true_pole {d : ℝ} (hd : 0<d) (β : ℝ)
    {z : ℂ} (hz : Complex.normSq z≤1) (hne : z≠1) :
    nativeHofer76CayleyDiskAut d β z≠1 := by
  intro h
  have hD := native_hofer_76_cayley_aut_den_nonzero_closed_disk hd β hz
  change nativeHofer76CayleyDiskNum d β z/nativeHofer76CayleyDiskDen d β z=1 at h
  have hND : nativeHofer76CayleyDiskNum d β z=nativeHofer76CayleyDiskDen d β z :=
    by simpa only [one_mul] using (div_eq_iff hD).mp h
  change nativeHofer76CayleyPositiveAffine d β z-(1-z)=nativeHofer76CayleyPositiveAffine d β z+(1-z) at hND
  have hW : (2:ℂ)*(1-z)=0 := by linear_combination -hND
  exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hW).resolve_left two_ne_zero)).symm

theorem native_hofer_76_actual_cayley_injective_away_from_one {z w : ℂ} (hz : z≠1) (hw : w≠1)
    (h : nativeHofer76RightCayley z=nativeHofer76RightCayley w) : z=w := by
  have hZ : (1:ℂ)-z≠0 := sub_ne_zero.mpr hz.symm
  have hW : (1:ℂ)-w≠0 := sub_ne_zero.mpr hw.symm
  have hCross := (div_eq_div_iff hZ hW).mp h
  apply mul_left_cancel₀ (two_ne_zero : (2:ℂ)≠0)
  linear_combination hCross

theorem native_hofer_76_cayley_aut_actual_affine_conjugation {d : ℝ} (hd : 0<d) (β : ℝ)
    {z : ℂ} (hz : Complex.normSq z≤1) (hne : z≠1) :
    nativeHofer76RightCayley (nativeHofer76CayleyDiskAut d β z)=
      (d:ℂ)*nativeHofer76RightCayley z+(β:ℂ)*Complex.I := by
  let U := nativeHofer76CayleyPositiveAffine d β z
  let W : ℂ := 1-z
  let N := U-W
  let D := U+W
  have hD : D≠0 := native_hofer_76_cayley_aut_den_nonzero_closed_disk hd β hz
  have hW : W≠0 := sub_ne_zero.mpr hne.symm
  have hPl : 1+N/D=2*U/D := by
    apply (eq_div_iff hD).mpr
    rw [add_mul,one_mul,div_mul_cancel₀ _ hD]
    dsimp [N,D]
    ring
  have hMi : 1-N/D=2*W/D := by
    apply (eq_div_iff hD).mpr
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hD]
    dsimp [N,D]
    ring
  change (1+N/D)/(1-N/D)=(d:ℂ)*((1+z)/W)+(β:ℂ)*Complex.I
  rw [hPl,hMi]
  calc
    (2*U/D)/(2*W/D)=U/W := by field_simp [hD,hW]
    _=(d:ℂ)*((1+z)/W)+(β:ℂ)*Complex.I := by
      apply (div_eq_iff hW).mpr
      rw [add_mul,mul_assoc (d:ℂ),div_mul_cancel₀ _ hW]
      rfl

theorem native_hofer_76_cayley_aut_actual_inverse {d : ℝ} (hd : 0<d) (β : ℝ)
    {z : ℂ} (hz : Complex.normSq z≤1) :
    nativeHofer76CayleyDiskAut d⁻¹ (-β/d) (nativeHofer76CayleyDiskAut d β z)=z := by
  have hdI : 0<d⁻¹ := inv_pos.mpr hd
  by_cases h : z=1
  · subst z
    rw [native_hofer_76_cayley_aut_fixes_true_pole hd,native_hofer_76_cayley_aut_fixes_true_pole hdI]
  have hC := (native_hofer_76_cayley_aut_closed_open_boundary_exact hd β hz).1
  have hNe := native_hofer_76_cayley_aut_away_from_true_pole hd β hz h
  apply native_hofer_76_actual_cayley_injective_away_from_one
    (native_hofer_76_cayley_aut_away_from_true_pole hdI (-β/d) hC hNe) h
  rw [native_hofer_76_cayley_aut_actual_affine_conjugation hdI (-β/d) hC hNe,
    native_hofer_76_cayley_aut_actual_affine_conjugation hd β hz h]
  push_cast
  have hdc : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
  field_simp [hdc]
  ring

theorem native_hofer_76_cayley_aut_actual_right_inverse {d : ℝ} (hd : 0<d) (β : ℝ)
    {z : ℂ} (hz : Complex.normSq z≤1) :
    nativeHofer76CayleyDiskAut d β (nativeHofer76CayleyDiskAut d⁻¹ (-β/d) z)=z := by
  have h : -(-β/d)/d⁻¹=β := by field_simp [hd.ne']
  simpa only [inv_inv,h] using native_hofer_76_cayley_aut_actual_inverse (inv_pos.mpr hd) (-β/d) hz

theorem native_hofer_76_cayley_aut_continuousOn_true_closed_disk {d : ℝ} (hd : 0<d) (β : ℝ) :
    ContinuousOn (nativeHofer76CayleyDiskAut d β) {z : ℂ|Complex.normSq z≤1} := by
  have hU : Continuous (nativeHofer76CayleyPositiveAffine d β) :=
    (continuous_const.mul (continuous_const.add continuous_id)).add
      (continuous_const.mul (continuous_const.sub continuous_id))
  have hW : Continuous (fun z : ℂ=>(1:ℂ)-z) := continuous_const.sub continuous_id
  have hN : Continuous (nativeHofer76CayleyDiskNum d β) := hU.sub hW
  have hD : Continuous (nativeHofer76CayleyDiskDen d β) := hU.add hW
  exact hN.continuousOn.div hD.continuousOn (fun _ hz=>native_hofer_76_cayley_aut_den_nonzero_closed_disk hd β hz)

#print axioms native_hofer_76_actual_cayley_aut_linear_fractional
#print axioms native_hofer_76_cayley_aut_closed_open_boundary_exact
#print axioms native_hofer_76_cayley_aut_actual_affine_conjugation
#print axioms native_hofer_76_cayley_aut_actual_inverse
#print axioms native_hofer_76_cayley_aut_actual_right_inverse
#print axioms native_hofer_76_cayley_aut_continuousOn_true_closed_disk
end CannasHarness.Smooth.Ch11HoferNativeBubble
