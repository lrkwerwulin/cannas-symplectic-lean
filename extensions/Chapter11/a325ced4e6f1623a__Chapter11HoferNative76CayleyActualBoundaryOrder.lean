import CannasHarness.Chapter11HoferNative76CayleyActualClosedDiskAutomorphism

/-! Counterclockwise order is the actual positive oriented
area of three distinct unit-circle points. The Cayley imaginary
coordinate is strictly decreasing after the true pole 1, and
positive affine transformations preserve the whole cyclic order. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
noncomputable section
open Set Function Complex
namespace CannasHarness.Smooth.Ch11HoferNativeBubble

def nativeHofer76ComplexCCWArea (x y z : ℂ) : ℝ :=
  (y.re-x.re)*(z.im-x.im)-(y.im-x.im)*(z.re-x.re)

def nativeHofer76RightCayleyY (z : ℂ) : ℝ := (nativeHofer76RightCayley z).im

theorem native_hofer_76_complex_ccw_area_cyclic (x y z : ℂ) :
    nativeHofer76ComplexCCWArea x y z=nativeHofer76ComplexCCWArea y z x := by
  unfold nativeHofer76ComplexCCWArea
  ring

theorem native_hofer_76_complex_ccw_area_rotation (c x y z : ℂ) :
    nativeHofer76ComplexCCWArea (c*x) (c*y) (c*z)=Complex.normSq c*nativeHofer76ComplexCCWArea x y z := by
  simp only [nativeHofer76ComplexCCWArea,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring

theorem native_hofer_76_right_cayley_exact_boundary_coordinates {z : ℂ}
    (hz : Complex.normSq z=1) (hne : z≠1) :
    0<1-z.re ∧ (nativeHofer76RightCayley z).re=0 ∧ nativeHofer76RightCayleyY z=z.im/(1-z.re) := by
  have hn : z.re*z.re+z.im*z.im=1 := hz
  have hd : Complex.normSq (1-z)=2*(1-z.re) := by
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    nlinarith only [hn]
  have hdP : 0<Complex.normSq (1-z) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hp : 0<1-z.re := by linarith only [hd,hdP]
  refine ⟨hp,?_,?_⟩
  · rw [nativeHofer76RightCayley,Complex.div_re,←add_div]
    have hN : (1+z).re*(1-z).re+(1+z).im*(1-z).im=0 := by
      simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
        Complex.one_re,Complex.one_im,zero_add]
      nlinarith only [hn]
    rw [hN,zero_div]
  · rw [nativeHofer76RightCayleyY,nativeHofer76RightCayley,Complex.div_im,←sub_div,hd]
    simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,zero_add]
    field_simp [hp.ne']
    ring

theorem native_hofer_76_right_cayley_boundary_is_pure_imaginary {z : ℂ}
    (hz : Complex.normSq z=1) (hne : z≠1) :
    nativeHofer76RightCayley z=((nativeHofer76RightCayleyY z:ℝ):ℂ)*Complex.I := by
  refine Complex.ext ?_ ?_
  · rw [(native_hofer_76_right_cayley_exact_boundary_coordinates hz hne).2.1]
    simp
  · simp [nativeHofer76RightCayleyY]

theorem native_hofer_76_right_cayley_one_anchor_area
    {z w : ℂ} (hz : Complex.normSq z=1) (hw : Complex.normSq w=1)
    (hz₁ : z≠1) (hw₁ : w≠1) :
    nativeHofer76ComplexCCWArea 1 z w =
      ((1-z.re)*(1-w.re))*(nativeHofer76RightCayleyY z-nativeHofer76RightCayleyY w) := by
  obtain ⟨hzP,_,hzC⟩ := native_hofer_76_right_cayley_exact_boundary_coordinates hz hz₁
  obtain ⟨hwP,_,hwC⟩ := native_hofer_76_right_cayley_exact_boundary_coordinates hw hw₁
  rw [hzC,hwC]
  simp only [nativeHofer76ComplexCCWArea,Complex.one_re,Complex.one_im,sub_zero]
  field_simp [hzP.ne',hwP.ne']
  ring

theorem native_hofer_76_right_cayley_anchor_order_iff
    {z w : ℂ} (hz : Complex.normSq z=1) (hw : Complex.normSq w=1)
    (hz₁ : z≠1) (hw₁ : w≠1) :
    0<nativeHofer76ComplexCCWArea 1 z w↔nativeHofer76RightCayleyY w<nativeHofer76RightCayleyY z := by
  rw [native_hofer_76_right_cayley_one_anchor_area hz hw hz₁ hw₁,
    mul_pos_iff_of_pos_left (mul_pos
      (native_hofer_76_right_cayley_exact_boundary_coordinates hz hz₁).1
      (native_hofer_76_right_cayley_exact_boundary_coordinates hw hw₁).1)]
  exact sub_pos

theorem native_hofer_76_cayley_aut_boundary_y_affine {d : ℝ} (hd : 0<d) (β : ℝ)
    {z : ℂ} (hz : Complex.normSq z≤1) (hz₁ : z≠1) :
    nativeHofer76RightCayleyY (nativeHofer76CayleyDiskAut d β z)=d*nativeHofer76RightCayleyY z+β := by
  unfold nativeHofer76RightCayleyY
  rw [native_hofer_76_cayley_aut_actual_affine_conjugation hd β hz hz₁]
  simp [Complex.add_im,Complex.mul_im]

theorem native_hofer_76_cayley_aut_preserves_real_boundary_order_from_pole
    {d : ℝ} (hd : 0<d) (β : ℝ) {z w : ℂ}
    (hz : Complex.normSq z=1) (hw : Complex.normSq w=1) (hz₁ : z≠1) (hw₁ : w≠1) :
    0<nativeHofer76ComplexCCWArea 1 (nativeHofer76CayleyDiskAut d β z) (nativeHofer76CayleyDiskAut d β w)
      ↔0<nativeHofer76ComplexCCWArea 1 z w := by
  rw [native_hofer_76_right_cayley_anchor_order_iff
    ((native_hofer_76_cayley_aut_closed_open_boundary_exact hd β hz.le).2.2 hz)
    ((native_hofer_76_cayley_aut_closed_open_boundary_exact hd β hw.le).2.2 hw)
    (native_hofer_76_cayley_aut_away_from_true_pole hd β hz.le hz₁)
    (native_hofer_76_cayley_aut_away_from_true_pole hd β hw.le hw₁),
    native_hofer_76_cayley_aut_boundary_y_affine hd β hw.le hw₁,
    native_hofer_76_cayley_aut_boundary_y_affine hd β hz.le hz₁,
    native_hofer_76_right_cayley_anchor_order_iff hz hw hz₁ hw₁,add_lt_add_iff_right,mul_lt_mul_iff_of_pos_left hd]

theorem native_hofer_76_right_cayley_boundary_inverse_coordinates {z : ℂ}
    (hz : Complex.normSq z=1) (hz₁ : z≠1) :
    let t := nativeHofer76RightCayleyY z
    z.re=(t^2-1)/(1+t^2) ∧ z.im=(2*t)/(1+t^2) := by
  let t := nativeHofer76RightCayleyY z
  have hW : (1:ℂ)-z≠0 := sub_ne_zero.mpr hz₁.symm
  have hMul : nativeHofer76RightCayley z*(1-z)=1+z := div_mul_cancel₀ _ hW
  rw [native_hofer_76_right_cayley_boundary_is_pure_imaginary hz hz₁] at hMul
  have hR : t*z.im=1+z.re := by
    simpa [t,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.sub_re,Complex.sub_im]
      using congrArg Complex.re hMul
  have hI : t*(1-z.re)=z.im := by
    simpa [t,Complex.mul_re,Complex.mul_im,Complex.add_im,Complex.sub_re,Complex.sub_im]
      using congrArg Complex.im hMul
  have hRP : z.re*(1+t^2)=t^2-1 := by nlinarith only [hR,congrArg (fun y : ℝ=>t*y) hI]
  have hPos : 0<1+t^2 := by positivity
  refine ⟨(eq_div_iff hPos.ne').mpr hRP,(eq_div_iff hPos.ne').mpr ?_⟩
  calc
    z.im*(1+t^2) = (t*(1-z.re))*(1+t^2) := by rw [hI]
    _=t*((1+t^2)-z.re*(1+t^2)) := by ring
    _=2*t := by rw [hRP]; ring

theorem native_hofer_76_right_cayley_full_oriented_area {x y z : ℂ}
    (hx : Complex.normSq x=1) (hy : Complex.normSq y=1) (hz : Complex.normSq z=1)
    (hx₁ : x≠1) (hy₁ : y≠1) (hz₁ : z≠1) :
    let a := nativeHofer76RightCayleyY x
    let b := nativeHofer76RightCayleyY y
    let c := nativeHofer76RightCayleyY z
    nativeHofer76ComplexCCWArea x y z =
      (4*(a-b)*(b-c)*(a-c))/((1+a^2)*(1+b^2)*(1+c^2)) := by
  obtain ⟨hxR,hxI⟩ := native_hofer_76_right_cayley_boundary_inverse_coordinates hx hx₁
  obtain ⟨hyR,hyI⟩ := native_hofer_76_right_cayley_boundary_inverse_coordinates hy hy₁
  obtain ⟨hzR,hzI⟩ := native_hofer_76_right_cayley_boundary_inverse_coordinates hz hz₁
  dsimp only
  unfold nativeHofer76ComplexCCWArea
  rw [hxR,hxI,hyR,hyI,hzR,hzI]
  have hA : 0<1+(nativeHofer76RightCayleyY x)^2 := by positivity
  have hB : 0<1+(nativeHofer76RightCayleyY y)^2 := by positivity
  have hC : 0<1+(nativeHofer76RightCayleyY z)^2 := by positivity
  field_simp [hA.ne',hB.ne',hC.ne']
  ring

theorem native_hofer_76_cayley_aut_preserves_ccw_true_cyclic_boundary_order
    {d : ℝ} (hd : 0<d) (β : ℝ) {x y z : ℂ}
    (hx : Complex.normSq x=1) (hy : Complex.normSq y=1) (hz : Complex.normSq z=1)
    (hxy : x≠y) (hyz : y≠z) (hxz : x≠z) :
    let F := nativeHofer76CayleyDiskAut d β
    0<nativeHofer76ComplexCCWArea (F x) (F y) (F z)↔0<nativeHofer76ComplexCCWArea x y z := by
  let F := nativeHofer76CayleyDiskAut d β
  change 0<nativeHofer76ComplexCCWArea (F x) (F y) (F z)↔0<nativeHofer76ComplexCCWArea x y z
  have h1 : F 1=1 := native_hofer_76_cayley_aut_fixes_true_pole hd β
  by_cases hx₁ : x=1
  · subst x
    rw [h1]
    exact native_hofer_76_cayley_aut_preserves_real_boundary_order_from_pole hd β hy hz hxy.symm hxz.symm
  by_cases hy₁ : y=1
  · subst y
    rw [native_hofer_76_complex_ccw_area_cyclic (F x) (F 1) (F z),
      native_hofer_76_complex_ccw_area_cyclic x 1 z,h1]
    exact native_hofer_76_cayley_aut_preserves_real_boundary_order_from_pole hd β hz hx hyz.symm hx₁
  by_cases hz₁ : z=1
  · subst z
    rw [native_hofer_76_complex_ccw_area_cyclic (F x) (F y) (F 1),
      native_hofer_76_complex_ccw_area_cyclic (F y) (F 1) (F x),
      native_hofer_76_complex_ccw_area_cyclic x y 1,native_hofer_76_complex_ccw_area_cyclic y 1 x,h1]
    exact native_hofer_76_cayley_aut_preserves_real_boundary_order_from_pole hd β hx hy hx₁ hy₁
  have hn (w : ℂ) (hw : Complex.normSq w=1) : Complex.normSq (F w)=1 :=
    (native_hofer_76_cayley_aut_closed_open_boundary_exact hd β hw.le).2.2 hw
  have he (w : ℂ) (hw : Complex.normSq w=1) (hw₁ : w≠1) : F w≠1 :=
    native_hofer_76_cayley_aut_away_from_true_pole hd β hw.le hw₁
  rw [native_hofer_76_right_cayley_full_oriented_area (hn x hx) (hn y hy) (hn z hz)
    (he x hx hx₁) (he y hy hy₁) (he z hz hz₁),
    native_hofer_76_right_cayley_full_oriented_area hx hy hz hx₁ hy₁ hz₁]
  simp only [F,native_hofer_76_cayley_aut_boundary_y_affine hd β hx.le hx₁,
    native_hofer_76_cayley_aut_boundary_y_affine hd β hy.le hy₁,
    native_hofer_76_cayley_aut_boundary_y_affine hd β hz.le hz₁] 
  rw [div_pos_iff_of_pos_right (by positivity),div_pos_iff_of_pos_right (by positivity)]
  have hScale (a b c : ℝ) :
      4*((d*a+β)-(d*b+β))*((d*b+β)-(d*c+β))*((d*a+β)-(d*c+β)) =
        d^3*(4*(a-b)*(b-c)*(a-c)) := by ring
  rw [hScale,mul_pos_iff_of_pos_left (pow_pos hd _)]

#print axioms native_hofer_76_right_cayley_exact_boundary_coordinates
#print axioms native_hofer_76_right_cayley_anchor_order_iff
#print axioms native_hofer_76_right_cayley_full_oriented_area
#print axioms native_hofer_76_cayley_aut_preserves_ccw_true_cyclic_boundary_order
end CannasHarness.Smooth.Ch11HoferNativeBubble
