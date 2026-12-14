import CannasHarness.Chapter11HoferNative76ActualRealRoundDiskNormalization

/-! Both actual maps are nonsingular complex Möbius fractions.
The denominators do not vanish on the original closed disk, and
the literal complex derivative is nonzero even at its boundary. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14500000
noncomputable section
open Set Function Complex
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "C" => nativeRoundBoundary 1

def NativeHofer76ActualMobiusOnClosedDisk (f : ℂ→ℂ) : Prop :=
  ∃ a b c e : ℂ,a*e-b*c≠0 ∧ (∀ w : ℂ,f w=(a*w+b)/(c*w+e)) ∧
    ∀ w : ℂ,Complex.normSq w≤1→
      c*w+e≠0 ∧ HasDerivAt f ((a*e-b*c)/(c*w+e)^2) w ∧ (a*e-b*c)/(c*w+e)^2≠0

private theorem native76_hasDerivAt_nonsingular_fraction
    {f : ℂ→ℂ} {a b c e : ℂ} (hf : ∀ w : ℂ,f w=(a*w+b)/(c*w+e))
    {w : ℂ} (hw : c*w+e≠0) :
    HasDerivAt f ((a*e-b*c)/(c*w+e)^2) w := by
  have h₁ : HasDerivAt (fun z : ℂ=>a*z+b) a w := by
    simpa only [id_eq,mul_one] using (((hasDerivAt_id w).const_mul a).add_const b)
  have h₂ : HasDerivAt (fun z : ℂ=>c*z+e) c w := by
    simpa only [id_eq,mul_one] using (((hasDerivAt_id w).const_mul c).add_const e)
  rw [show f=(fun z : ℂ=>(a*z+b)/(c*z+e)) from funext hf]
  have h : a*(c*w+e)-(a*w+b)*c=a*e-b*c := by ring
  simpa only [h] using h₁.fun_div h₂ hw

theorem native_hofer_76_actual_complex_normalize_is_nonsingular_holomorphic_mobius
    {p : ℂ} (hp : Complex.normSq p=1) {d : ℝ} (hd : 0<d) (β : ℝ) :
    NativeHofer76ActualMobiusOnClosedDisk (nativeHofer76ComplexNormalize p d β) := by
  let a : ℂ := (d:ℂ)-(β:ℂ)*Complex.I+1
  let b : ℂ := (d:ℂ)+(β:ℂ)*Complex.I-1
  let c : ℂ := (d:ℂ)-(β:ℂ)*Complex.I-1
  let e : ℂ := (d:ℂ)+(β:ℂ)*Complex.I+1
  have hBase : a*e-b*c=4*(d:ℂ) := (native_hofer_76_actual_cayley_aut_linear_fractional d β 0).2.2
  have hD : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
  have hStar : star p≠0 :=
    Complex.normSq_pos.mp (by rw [Complex.star_def,Complex.normSq_conj,hp]; norm_num)
  have hDet : (a*star p)*e-b*(c*star p)≠0 := by
    rw [show (a*star p)*e-b*(c*star p)=(a*e-b*c)*star p by ring,hBase]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hD) hStar
  have hNum (w : ℂ) : nativeHofer76CayleyDiskNum d β (star p*w)=(a*star p)*w+b := by
    have h : nativeHofer76CayleyDiskNum d β (star p*w)=a*(star p*w)+b :=
      (native_hofer_76_actual_cayley_aut_linear_fractional d β (star p*w)).1
    rw [h,mul_assoc]
  have hDen (w : ℂ) : nativeHofer76CayleyDiskDen d β (star p*w)=(c*star p)*w+e := by
    have h : nativeHofer76CayleyDiskDen d β (star p*w)=c*(star p*w)+e :=
      (native_hofer_76_actual_cayley_aut_linear_fractional d β (star p*w)).2.1
    rw [h,mul_assoc]
  have hF (w : ℂ) : nativeHofer76ComplexNormalize p d β w=((a*star p)*w+b)/((c*star p)*w+e) := by
    rw [nativeHofer76ComplexNormalize,nativeHofer76CayleyDiskAut,hNum,hDen]
  refine ⟨a*star p,b,c*star p,e,hDet,hF,?_⟩
  intro w hw
  have hn : Complex.normSq (star p*w)≤1 := (native_hofer_76_true_unit_rotation_normSq hp w).2 ▸ hw
  have hS : (c*star p)*w+e≠0 := hDen w ▸ native_hofer_76_cayley_aut_den_nonzero_closed_disk hd β hn
  exact ⟨hS,native76_hasDerivAt_nonsingular_fraction hF hS,div_ne_zero hDet (pow_ne_zero 2 hS)⟩

theorem native_hofer_76_actual_complex_denormalize_is_nonsingular_holomorphic_mobius
    {p : ℂ} (hp : Complex.normSq p=1) {d : ℝ} (hd : 0<d) (β : ℝ) :
    NativeHofer76ActualMobiusOnClosedDisk (nativeHofer76ComplexDenormalize p d β) := by
  let k := d⁻¹
  let t := -β/d
  have hk : 0<k := inv_pos.mpr hd
  let a : ℂ := (k:ℂ)-(t:ℂ)*Complex.I+1
  let b : ℂ := (k:ℂ)+(t:ℂ)*Complex.I-1
  let c : ℂ := (k:ℂ)-(t:ℂ)*Complex.I-1
  let e : ℂ := (k:ℂ)+(t:ℂ)*Complex.I+1
  have hBase : a*e-b*c=4*(k:ℂ) := (native_hofer_76_actual_cayley_aut_linear_fractional k t 0).2.2
  have hK : (k:ℂ)≠0 := by exact_mod_cast hk.ne'
  have hP : p≠0 := Complex.normSq_pos.mp (by rw [hp]; norm_num)
  have hDet : (p*a)*e-(p*b)*c≠0 := by
    rw [show (p*a)*e-(p*b)*c=p*(a*e-b*c) by ring,hBase]
    exact mul_ne_zero hP (mul_ne_zero (by norm_num) hK)
  have hNum (w : ℂ) : nativeHofer76CayleyDiskNum k t w=a*w+b :=
    (native_hofer_76_actual_cayley_aut_linear_fractional k t w).1
  have hDen (w : ℂ) : nativeHofer76CayleyDiskDen k t w=c*w+e :=
    (native_hofer_76_actual_cayley_aut_linear_fractional k t w).2.1
  have hF (w : ℂ) : nativeHofer76ComplexDenormalize p d β w=((p*a)*w+(p*b))/(c*w+e) := by
    change p*(nativeHofer76CayleyDiskNum k t w/nativeHofer76CayleyDiskDen k t w)=_
    rw [hNum,hDen]
    simp only [div_eq_mul_inv]
    ring
  refine ⟨p*a,p*b,c,e,hDet,hF,?_⟩
  intro w hw
  have hS : c*w+e≠0 := hDen w ▸ native_hofer_76_cayley_aut_den_nonzero_closed_disk hk t hw
  exact ⟨hS,native76_hasDerivAt_nonsingular_fraction hF hS,div_ne_zero hDet (pow_ne_zero 2 hS)⟩

theorem native_hofer_76_actual_inverse_complex_mobius_preserves_ccw
    {p : ℂ} (hp : Complex.normSq p=1) {d : ℝ} (hd : 0<d) (β : ℝ)
    {x y z : ℂ} (hx : Complex.normSq x=1) (hy : Complex.normSq y=1) (hz : Complex.normSq z=1)
    (hxy : x≠y) (hyz : y≠z) (hxz : x≠z) :
    let G := nativeHofer76ComplexDenormalize p d β
    0<nativeHofer76ComplexCCWArea (G x) (G y) (G z)↔0<nativeHofer76ComplexCCWArea x y z := by
  let G := nativeHofer76ComplexDenormalize p d β
  let F := nativeHofer76ComplexNormalize p d β
  have hn (w : ℂ) (hw : Complex.normSq w=1) : Complex.normSq (G w)=1 := by
    change Complex.normSq (p*nativeHofer76CayleyDiskAut d⁻¹ (-β/d) w)=1
    rw [(native_hofer_76_true_unit_rotation_normSq hp _).1]
    exact (native_hofer_76_cayley_aut_closed_open_boundary_exact (inv_pos.mpr hd) (-β/d) hw.le).2.2 hw
  have hi (w : ℂ) (hw : Complex.normSq w=1) : F (G w)=w :=
    (native_hofer_76_true_complex_normalizing_maps_are_inverse hp hd β hw.le).2
  have hne {v w : ℂ} (hv : Complex.normSq v=1) (hw : Complex.normSq w=1) (hvw : v≠w) :
      G v≠G w := fun he=>hvw ((hi v hv).symm.trans ((congrArg F he).trans (hi w hw)))
  have H := native_hofer_76_true_complex_normalize_preserves_ccw hp hd β (hn x hx) (hn y hy) (hn z hz)
    (hne hx hy hxy) (hne hy hz hyz) (hne hx hz hxz)
  change (0<nativeHofer76ComplexCCWArea (F (G x)) (F (G y)) (F (G z))) ↔
    0<nativeHofer76ComplexCCWArea (G x) (G y) (G z) at H
  rw [hi x hx,hi y hy,hi z hz] at H
  exact H.symm

theorem native_hofer_76_actual_given_three_leaf_hits_reparametrize_with_fixed_marks
    {M : Type*} (u : P→M) (L₁ L₂ L₃ : Set M) (x y z : P)
    (hx : x∈C) (hy : y∈C) (hz : z∈C) (hccw : 0<nativeHofer76ActualRealCCWArea x y z)
    (h₁ : u x∈L₁) (h₂ : u y∈L₂) (h₃ : u z∈L₃) :
    ∃ d β : ℝ,0<d ∧
      let p := Complex.equivRealProdCLM.symm x
      let G := nativeHofer76RealDenormalize p d β
      NativeHofer76ActualMobiusOnClosedDisk (nativeHofer76ComplexDenormalize p d β) ∧
      u (G (1,0))∈L₁ ∧ u (G (0,1))∈L₂ ∧ u (G (-1,0))∈L₃ := by
  obtain ⟨d,β,hd,_,_,_,h₁G,h₂G,h₃G,_⟩ :=
    actual_native_hofer_76_three_ccw_true_boundary_marks_have_real_disk_automorphism x y z hx hy hz hccw
  have hp : Complex.normSq (Complex.equivRealProdCLM.symm x)=1 := by
    change nativeHoferRadiusSq x=(1:ℝ)^2 at hx
    simpa only [native_hofer_76_original_radiusSq_eq_complex,one_pow] using hx
  refine ⟨d,β,hd,native_hofer_76_actual_complex_denormalize_is_nonsingular_holomorphic_mobius hp hd β,?_,?_,?_⟩
  · rw [h₁G]; exact h₁
  · rw [h₂G]; exact h₂
  · rw [h₃G]; exact h₃

#print axioms native_hofer_76_actual_complex_normalize_is_nonsingular_holomorphic_mobius
#print axioms native_hofer_76_actual_complex_denormalize_is_nonsingular_holomorphic_mobius
#print axioms native_hofer_76_actual_inverse_complex_mobius_preserves_ccw
#print axioms native_hofer_76_actual_given_three_leaf_hits_reparametrize_with_fixed_marks
end CannasHarness.Smooth.Ch11HoferNativeBubble
