import CannasHarness.Chapter11HoferNative76CayleyActualBoundaryOrder

/-! The true three distinct CCW boundary values go to (1,i,-1)
in that order by a unit rotation followed by the previously
verified positive affine Cayley disk automorphism. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12500000
noncomputable section
open Set Function Complex
namespace CannasHarness.Smooth.Ch11HoferNativeBubble

theorem native_hofer_76_true_unit_rotation_mul_star_inverse {p : ℂ} (hp : Complex.normSq p=1) (z : ℂ) :
    p*(star p*z)=z ∧ star p*(p*z)=z := by
  have h : p*star p=(1:ℂ) := by
    rw [Complex.star_def,Complex.mul_conj,hp,Complex.ofReal_one]
  exact ⟨by rw [←mul_assoc,h,one_mul],
    by rw [←mul_assoc,mul_comm (star p) p,h,one_mul]⟩

theorem native_hofer_76_true_unit_rotation_normSq {p : ℂ} (hp : Complex.normSq p=1) (z : ℂ) :
    Complex.normSq (p*z)=Complex.normSq z ∧ Complex.normSq (star p*z)=Complex.normSq z := by
  exact ⟨by rw [Complex.normSq_mul,hp,one_mul],
    by rw [Complex.normSq_mul,Complex.star_def,Complex.normSq_conj,hp,one_mul]⟩

private theorem eq76_imag_ne_pole : Complex.I≠1 := by
  intro h
  have hr := congrArg Complex.re h
  norm_num at hr

private theorem eq76_negative_one_ne_pole : (-1:ℂ)≠1 := by norm_num

theorem native_hofer_76_actual_Cayley_at_imaginary_mark :
    nativeHofer76RightCayley Complex.I=Complex.I := by
  unfold nativeHofer76RightCayley
  apply (div_eq_iff (sub_ne_zero.mpr eq76_imag_ne_pole.symm)).mpr
  rw [mul_sub,mul_one,Complex.I_mul_I,sub_neg_eq_add,add_comm]

theorem native_hofer_76_actual_Cayley_at_negative_one_mark :
    nativeHofer76RightCayley (-1)=0 := by simp [nativeHofer76RightCayley]

def nativeHofer76ComplexNormalize (x : ℂ) (d β : ℝ) (z : ℂ) : ℂ :=
  nativeHofer76CayleyDiskAut d β (star x*z)
def nativeHofer76ComplexDenormalize (x : ℂ) (d β : ℝ) (z : ℂ) : ℂ :=
  x*nativeHofer76CayleyDiskAut d⁻¹ (-β/d) z

theorem native_hofer_76_true_complex_normalizing_maps_are_inverse {x : ℂ} (hx : Complex.normSq x=1)
    {d : ℝ} (hd : 0<d) (β : ℝ) {z : ℂ} (hz : Complex.normSq z≤1) :
    nativeHofer76ComplexDenormalize x d β (nativeHofer76ComplexNormalize x d β z)=z ∧
    nativeHofer76ComplexNormalize x d β (nativeHofer76ComplexDenormalize x d β z)=z := by
  have hNorm : Complex.normSq (star x*z)≤1 := (native_hofer_76_true_unit_rotation_normSq hx z).2 ▸ hz
  unfold nativeHofer76ComplexNormalize nativeHofer76ComplexDenormalize
  refine ⟨?_,?_⟩
  · rw [native_hofer_76_cayley_aut_actual_inverse hd β hNorm]
    exact (native_hofer_76_true_unit_rotation_mul_star_inverse hx z).1
  · rw [(native_hofer_76_true_unit_rotation_mul_star_inverse hx _).2]
    exact native_hofer_76_cayley_aut_actual_right_inverse hd β hz

theorem native_hofer_76_true_complex_normalize_preserves_ccw
    {p : ℂ} (hp : Complex.normSq p=1) {d : ℝ} (hd : 0<d) (β : ℝ)
    {x y z : ℂ} (hx : Complex.normSq x=1) (hy : Complex.normSq y=1) (hz : Complex.normSq z=1)
    (hxy : x≠y) (hyz : y≠z) (hxz : x≠z) :
    let F := nativeHofer76ComplexNormalize p d β
    0<nativeHofer76ComplexCCWArea (F x) (F y) (F z)↔0<nativeHofer76ComplexCCWArea x y z := by
  have hn (w : ℂ) (hw : Complex.normSq w=1) : Complex.normSq (star p*w)=1 :=
    (native_hofer_76_true_unit_rotation_normSq hp w).2.trans hw
  have hinj : Injective (fun z : ℂ=>star p*z) := by
    apply mul_right_injective₀
    have he : Complex.normSq (star p)=1 := by rw [Complex.star_def,Complex.normSq_conj,hp]
    exact Complex.normSq_pos.mp (by rw [he]; norm_num)
  simp only [nativeHofer76ComplexNormalize]
  have hOrder := native_hofer_76_cayley_aut_preserves_ccw_true_cyclic_boundary_order hd β
    (hn x hx) (hn y hy) (hn z hz) (fun h=>hxy (hinj h)) (fun h=>hyz (hinj h)) (fun h=>hxz (hinj h))
  change (0<nativeHofer76ComplexCCWArea (nativeHofer76CayleyDiskAut d β (star p*x))
    (nativeHofer76CayleyDiskAut d β (star p*y)) (nativeHofer76CayleyDiskAut d β (star p*z))) ↔
    0<nativeHofer76ComplexCCWArea (star p*x) (star p*y) (star p*z) at hOrder
  rw [hOrder,native_hofer_76_complex_ccw_area_rotation,Complex.star_def,Complex.normSq_conj,hp,one_mul]

theorem actual_native_hofer_76_complex_three_ccw_marks_normalize_both_ways
    (x y z : ℂ) (hx : Complex.normSq x=1) (hy : Complex.normSq y=1) (hz : Complex.normSq z=1)
    (hccw : 0<nativeHofer76ComplexCCWArea x y z) :
    ∃ d β : ℝ, 0<d ∧
      nativeHofer76ComplexNormalize x d β x=1 ∧
      nativeHofer76ComplexNormalize x d β y=Complex.I ∧
      nativeHofer76ComplexNormalize x d β z= -1 ∧
      nativeHofer76ComplexDenormalize x d β 1=x ∧
      nativeHofer76ComplexDenormalize x d β Complex.I=y ∧
      nativeHofer76ComplexDenormalize x d β (-1)=z := by
  have hxy : x≠y := by
    intro h
    subst y
    simp [nativeHofer76ComplexCCWArea] at hccw
  have hxz : x≠z := by
    intro h
    subst z
    simp [nativeHofer76ComplexCCWArea] at hccw
  let w := star x*y
  let v := star x*z
  have hx₁ : star x*x=1 := by
    have h := (native_hofer_76_true_unit_rotation_mul_star_inverse hx (1:ℂ)).2
    simpa only [mul_one] using h
  have hW : Complex.normSq w=1 := (native_hofer_76_true_unit_rotation_normSq hx y).2.trans hy
  have hV : Complex.normSq v=1 := (native_hofer_76_true_unit_rotation_normSq hx z).2.trans hz
  have hW₁ : w≠1 := fun he=>hxy (by
    calc
      x=x*1 := (mul_one x).symm
      _=x*w := by rw [he]
      _=y := (native_hofer_76_true_unit_rotation_mul_star_inverse hx y).1)
  have hV₁ : v≠1 := fun he=>hxz (by
    calc
      x=x*1 := (mul_one x).symm
      _=x*v := by rw [he]
      _=z := (native_hofer_76_true_unit_rotation_mul_star_inverse hx z).1)
  have hRot : nativeHofer76ComplexCCWArea (star x*x) w v=nativeHofer76ComplexCCWArea x y z := by
    change nativeHofer76ComplexCCWArea (star x*x) (star x*y) (star x*z)=_
    rw [native_hofer_76_complex_ccw_area_rotation (star x) x y z,Complex.star_def,Complex.normSq_conj,hx,one_mul]
  have hCC : 0<nativeHofer76ComplexCCWArea 1 w v := by
    rw [hx₁] at hRot
    rwa [hRot]
  let g := nativeHofer76RightCayleyY w-nativeHofer76RightCayleyY v
  have hg : 0<g := sub_pos.mpr ((native_hofer_76_right_cayley_anchor_order_iff hW hV hW₁ hV₁).mp hCC)
  let d := g⁻¹
  let β := -d*nativeHofer76RightCayleyY v
  have hd : 0<d := inv_pos.mpr hg
  have hAff (q : ℂ) (hq : Complex.normSq q=1) (hq₁ : q≠1) :
      nativeHofer76RightCayley (nativeHofer76CayleyDiskAut d β q)=
        ((d*nativeHofer76RightCayleyY q+β:ℝ):ℂ)*Complex.I := by
    rw [native_hofer_76_cayley_aut_actual_affine_conjugation hd β hq.le hq₁,
      native_hofer_76_right_cayley_boundary_is_pure_imaginary hq hq₁]
    push_cast
    ring
  have hFw : nativeHofer76CayleyDiskAut d β w=Complex.I := by
    apply native_hofer_76_actual_cayley_injective_away_from_one
      (native_hofer_76_cayley_aut_away_from_true_pole hd β hW.le hW₁) eq76_imag_ne_pole
    have hA : d*nativeHofer76RightCayleyY w+β=1 := by
      have hE : d*nativeHofer76RightCayleyY w+β=d*g := by dsimp [β,g]; ring
      rw [hE,show d=g⁻¹ from rfl,inv_mul_cancel₀ hg.ne']
    rw [hAff w hW hW₁,hA,Complex.ofReal_one,one_mul,native_hofer_76_actual_Cayley_at_imaginary_mark]
  have hFv : nativeHofer76CayleyDiskAut d β v= -1 := by
    apply native_hofer_76_actual_cayley_injective_away_from_one
      (native_hofer_76_cayley_aut_away_from_true_pole hd β hV.le hV₁) eq76_negative_one_ne_pole
    have hA : d*nativeHofer76RightCayleyY v+β=0 := by dsimp [β]; ring
    rw [hAff v hV hV₁,hA,Complex.ofReal_zero,zero_mul,native_hofer_76_actual_Cayley_at_negative_one_mark]
  have hFx : nativeHofer76ComplexNormalize x d β x=1 := by
    rw [nativeHofer76ComplexNormalize,hx₁,native_hofer_76_cayley_aut_fixes_true_pole hd β]
  refine ⟨d,β,hd,hFx,hFw,hFv,?_,?_,?_⟩
  · exact hFx ▸ (native_hofer_76_true_complex_normalizing_maps_are_inverse hx hd β hx.le).1
  · exact hFw ▸ (native_hofer_76_true_complex_normalizing_maps_are_inverse hx hd β hy.le).1
  · exact hFv ▸ (native_hofer_76_true_complex_normalizing_maps_are_inverse hx hd β hz.le).1

#print axioms native_hofer_76_true_complex_normalizing_maps_are_inverse
#print axioms native_hofer_76_true_complex_normalize_preserves_ccw
#print axioms actual_native_hofer_76_complex_three_ccw_marks_normalize_both_ways
end CannasHarness.Smooth.Ch11HoferNativeBubble
