import CannasHarness.Chapter11HoferNative76ActualComplexTripleNormalization
import CannasHarness.Chapter11HoferNative76ActualCounterclockwiseUnitArcs

/-! A genuine homeomorphism of the actual original real closed
disk, also of the interior and boundary, with explicit Möbius
coefficients, inverse and both sets of three exact mark values. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17500000
noncomputable section
open Set Function Topology Complex
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "ℰ" => Complex.equivRealProdCLM
local notation "K" => nativeHoferRoundClosedDisk 1
local notation "O" => nativeHoferRoundDisk 1
local notation "C" => nativeRoundBoundary 1

def nativeHofer76ActualRealCCWArea (x y z : P) : ℝ :=
  (y.1-x.1)*(z.2-x.2)-(y.2-x.2)*(z.1-x.1)

def nativeHofer76RealNormalize (p : ℂ) (d β : ℝ) (z : P) : P :=
  ℰ (nativeHofer76ComplexNormalize p d β (Complex.equivRealProdCLM.symm z))
def nativeHofer76RealDenormalize (p : ℂ) (d β : ℝ) (z : P) : P :=
  ℰ (nativeHofer76ComplexDenormalize p d β (Complex.equivRealProdCLM.symm z))

theorem native_hofer_76_original_radiusSq_eq_complex (z : P) :
    nativeHoferRadiusSq z=Complex.normSq (Complex.equivRealProdCLM.symm z)  := by
  rw [Complex.normSq_apply]
  change z.1^2+z.2^2=z.1*z.1+z.2*z.2
  ring

theorem native_hofer_76_original_real_ccw_area_eq_complex (x y z : P) :
    nativeHofer76ActualRealCCWArea x y z=nativeHofer76ComplexCCWArea (Complex.equivRealProdCLM.symm x) (Complex.equivRealProdCLM.symm y) (Complex.equivRealProdCLM.symm z) := rfl

theorem native_hofer_76_real_normalizing_maps_preserve_literal_radial_conditions
    {p : ℂ} (hp : Complex.normSq p=1) {d : ℝ} (hd : 0<d) (β : ℝ) :
    let F := nativeHofer76RealNormalize p d β
    let G := nativeHofer76RealDenormalize p d β
    (MapsTo F K K ∧ MapsTo F O O ∧ MapsTo F C C) ∧
      (MapsTo G K K ∧ MapsTo G O O ∧ MapsTo G C C) := by
  let F := nativeHofer76RealNormalize p d β
  let G := nativeHofer76RealDenormalize p d β
  have hNF (z : P) : nativeHoferRadiusSq (F z)=
      Complex.normSq (nativeHofer76CayleyDiskAut d β (star p*(Complex.equivRealProdCLM.symm z))) := by
    rw [native_hofer_76_original_radiusSq_eq_complex]
    simp only [F,nativeHofer76RealNormalize,nativeHofer76ComplexNormalize,
      ContinuousLinearEquiv.symm_apply_apply]
  have hNG (z : P) : nativeHoferRadiusSq (G z)=
      Complex.normSq (nativeHofer76CayleyDiskAut d⁻¹ (-β/d) (Complex.equivRealProdCLM.symm z)) := by
    rw [native_hofer_76_original_radiusSq_eq_complex]
    simp only [G,nativeHofer76RealDenormalize,nativeHofer76ComplexDenormalize,
      ContinuousLinearEquiv.symm_apply_apply]
    exact (native_hofer_76_true_unit_rotation_normSq hp _).1
  have hR (z : P) : Complex.normSq (star p*Complex.equivRealProdCLM.symm z)=nativeHoferRadiusSq z :=
    (native_hofer_76_true_unit_rotation_normSq hp _).2.trans (native_hofer_76_original_radiusSq_eq_complex z).symm
  have hS (z : P) (hz : nativeHoferRadiusSq z≤1) :
      (nativeHoferRadiusSq (F z)≤1 ∧ (nativeHoferRadiusSq z<1→nativeHoferRadiusSq (F z)<1) ∧
        (nativeHoferRadiusSq z=1→nativeHoferRadiusSq (F z)=1)) ∧
      (nativeHoferRadiusSq (G z)≤1 ∧ (nativeHoferRadiusSq z<1→nativeHoferRadiusSq (G z)<1) ∧
        (nativeHoferRadiusSq z=1→nativeHoferRadiusSq (G z)=1)) := by
    rw [hNF,hNG]
    exact ⟨by rw [←hR z] at hz ⊢; exact native_hofer_76_cayley_aut_closed_open_boundary_exact hd β hz,
      by rw [native_hofer_76_original_radiusSq_eq_complex z] at hz ⊢
         exact native_hofer_76_cayley_aut_closed_open_boundary_exact (inv_pos.mpr hd) (-β/d) hz⟩
  have hK (z : P) : z∈K↔nativeHoferRadiusSq z≤1 := by
    change nativeHoferRadiusSq z≤(1:ℝ)^2↔_
    rw [one_pow]
  have hO (z : P) : z∈O↔nativeHoferRadiusSq z<1 := by
    change nativeHoferRadiusSq z<(1:ℝ)^2↔_
    rw [one_pow]
  have hC (z : P) : z∈C↔nativeHoferRadiusSq z=1 := by
    change nativeHoferRadiusSq z=(1:ℝ)^2↔_
    rw [one_pow]
  exact ⟨⟨fun z hz=>(hK _).mpr (hS z ((hK z).mp hz)).1.1,
      fun z hz=>(hO _).mpr ((hS z ((hO z).mp hz).le).1.2.1 ((hO z).mp hz)),
      fun z hz=>(hC _).mpr ((hS z ((hC z).mp hz).le).1.2.2 ((hC z).mp hz))⟩,
    ⟨fun z hz=>(hK _).mpr (hS z ((hK z).mp hz)).2.1,
      fun z hz=>(hO _).mpr ((hS z ((hO z).mp hz).le).2.2.1 ((hO z).mp hz)),
      fun z hz=>(hC _).mpr ((hS z ((hC z).mp hz).le).2.2.2 ((hC z).mp hz))⟩⟩

theorem native_hofer_76_actual_real_continuous_inverse_maps_on_true_closed_disk
    {p : ℂ} (hp : Complex.normSq p=1) {d : ℝ} (hd : 0<d) (β : ℝ) :
    let F := nativeHofer76RealNormalize p d β
    let G := nativeHofer76RealDenormalize p d β
    ContinuousOn F K ∧ ContinuousOn G K ∧ LeftInvOn G F K ∧ LeftInvOn F G K := by
  have hNorm (z : P) (hz : z∈K) : Complex.normSq (Complex.equivRealProdCLM.symm z)≤1 := by
    change nativeHoferRadiusSq z≤(1:ℝ)^2 at hz
    simpa only [native_hofer_76_original_radiusSq_eq_complex,one_pow] using hz
  have hRz : Continuous (fun z : P=>star p*(Complex.equivRealProdCLM.symm z)) := continuous_const.mul Complex.equivRealProdCLM.symm.continuous
  have hF : ContinuousOn (nativeHofer76RealNormalize p d β) K :=
    Complex.equivRealProdCLM.continuous.comp_continuousOn
      ((native_hofer_76_cayley_aut_continuousOn_true_closed_disk hd β).comp hRz.continuousOn
        (fun z hz=>by
          change Complex.normSq (star p*Complex.equivRealProdCLM.symm z)≤1
          rw [(native_hofer_76_true_unit_rotation_normSq hp (Complex.equivRealProdCLM.symm z)).2]
          exact hNorm z hz))
  have hD : ContinuousOn (fun z : P=>nativeHofer76CayleyDiskAut d⁻¹ (-β/d) (Complex.equivRealProdCLM.symm z)) K :=
    (native_hofer_76_cayley_aut_continuousOn_true_closed_disk (inv_pos.mpr hd) (-β/d)).comp
      Complex.equivRealProdCLM.symm.continuous.continuousOn hNorm
  have hG : ContinuousOn (nativeHofer76RealDenormalize p d β) K :=
    Complex.equivRealProdCLM.continuous.comp_continuousOn (continuousOn_const.mul hD)
  refine ⟨hF,hG,?_,?_⟩
  · intro z hz
    simp only [nativeHofer76RealDenormalize,nativeHofer76RealNormalize,
      ContinuousLinearEquiv.symm_apply_apply]
    exact (congrArg (fun w : ℂ=>ℰ w) (native_hofer_76_true_complex_normalizing_maps_are_inverse
      hp hd β (hNorm z hz)).1).trans (Complex.equivRealProdCLM.apply_symm_apply z)
  · intro z hz
    simp only [nativeHofer76RealDenormalize,nativeHofer76RealNormalize,
      ContinuousLinearEquiv.symm_apply_apply]
    exact (congrArg (fun w : ℂ=>ℰ w) (native_hofer_76_true_complex_normalizing_maps_are_inverse
      hp hd β (hNorm z hz)).2).trans (Complex.equivRealProdCLM.apply_symm_apply z)

theorem native_hofer_76_actual_real_restrict_homeomorph
    {p : ℂ} (hp : Complex.normSq p=1) {d : ℝ} (hd : 0<d) (β : ℝ)
    (U : Set P) (hUK : U⊆K)
    (hF : MapsTo (nativeHofer76RealNormalize p d β) U U)
    (hG : MapsTo (nativeHofer76RealDenormalize p d β) U U) :
    ∃ e : U≃ₜ U,(∀ z : U,(e z).val=nativeHofer76RealNormalize p d β z.val) ∧
      ∀ z : U,(e.symm z).val=nativeHofer76RealDenormalize p d β z.val := by
  obtain ⟨hf,hg,hl,hr⟩ := native_hofer_76_actual_real_continuous_inverse_maps_on_true_closed_disk hp hd β
  let e : U≃ₜ U := {
    toFun z := ⟨_,hF z.prop⟩
    invFun z := ⟨_,hG z.prop⟩
    left_inv z := Subtype.ext (hl (hUK z.prop))
    right_inv z := Subtype.ext (hr (hUK z.prop))
    continuous_toFun := Continuous.subtype_mk (continuousOn_iff_continuous_restrict.mp (hf.mono hUK)) _
    continuous_invFun := Continuous.subtype_mk (continuousOn_iff_continuous_restrict.mp (hg.mono hUK)) _ }
  exact ⟨e,fun _=>rfl,fun _=>rfl⟩

theorem native_hofer_76_actual_real_normalize_is_true_mobius_fraction
    {p : ℂ} (hp : Complex.normSq p=1) {d : ℝ} (hd : 0<d) (β : ℝ) :
    ∃ a b c e : ℂ,a*e-b*c≠0 ∧ ∀ z∈K,c*Complex.equivRealProdCLM.symm z+e≠0 ∧
      Complex.equivRealProdCLM.symm (nativeHofer76RealNormalize p d β z)=(a*Complex.equivRealProdCLM.symm z+b)/(c*Complex.equivRealProdCLM.symm z+e) := by
  let c : ℂ := (d:ℂ)-(β:ℂ)*Complex.I-1
  let e : ℂ := (d:ℂ)+(β:ℂ)*Complex.I+1
  let a : ℂ := (d:ℂ)-(β:ℂ)*Complex.I+1
  let b : ℂ := (d:ℂ)+(β:ℂ)*Complex.I-1
  have he : a*e-b*c=4*(d:ℂ) := (native_hofer_76_actual_cayley_aut_linear_fractional d β 0).2.2
  have hD : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
  have hp' : star p≠0 := Complex.normSq_pos.mp (by rw [Complex.star_def,Complex.normSq_conj,hp]; norm_num)
  have hDet : a*star p*e-b*(c*star p)≠0 := by
    have h : a*star p*e-b*(c*star p)=(a*e-b*c)*star p := by ring
    rw [h,he]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hD) hp'
  refine ⟨a*star p,b,c*star p,e,hDet,?_⟩
  intro z hz
  let w := star p*(Complex.equivRealProdCLM.symm z)
  have hN : Complex.normSq w≤1 := by
    rw [show Complex.normSq w=nativeHoferRadiusSq z from
      (native_hofer_76_true_unit_rotation_normSq hp (Complex.equivRealProdCLM.symm z)).2.trans
        (native_hofer_76_original_radiusSq_eq_complex z).symm]
    change nativeHoferRadiusSq z≤(1:ℝ)^2 at hz
    simpa only [one_pow] using hz
  have hDen := native_hofer_76_cayley_aut_den_nonzero_closed_disk hd β hN
  obtain ⟨hA,hB,_⟩ := native_hofer_76_actual_cayley_aut_linear_fractional d β w
  have hNA : nativeHofer76CayleyDiskNum d β w=(a*star p)*Complex.equivRealProdCLM.symm z+b := by
    rw [hA]
    change a*(star p*Complex.equivRealProdCLM.symm z)+b=_
    ring
  have hNB : nativeHofer76CayleyDiskDen d β w=(c*star p)*Complex.equivRealProdCLM.symm z+e := by
    rw [hB]
    change c*(star p*Complex.equivRealProdCLM.symm z)+e=_
    ring
  refine ⟨hNB ▸ hDen,?_⟩
  simp only [nativeHofer76RealNormalize,nativeHofer76ComplexNormalize,
    ContinuousLinearEquiv.symm_apply_apply,nativeHofer76CayleyDiskAut]
  exact congrArg₂ (·/·) hNA hNB

theorem actual_native_hofer_76_three_ccw_true_boundary_marks_have_real_disk_automorphism
    (x y z : P) (hx : x∈C) (hy : y∈C) (hz : z∈C) (hccw : 0<nativeHofer76ActualRealCCWArea x y z) :
    ∃ d β : ℝ,0<d ∧
      let p := Complex.equivRealProdCLM.symm x
      let F := nativeHofer76RealNormalize p d β
      let G := nativeHofer76RealDenormalize p d β
      F x=(1,0) ∧ F y=(0,1) ∧ F z=(-1,0) ∧ G (1,0)=x ∧ G (0,1)=y ∧ G (-1,0)=z ∧
      (∃ e : K≃ₜ K,(∀ v : K,(e v).val=F v.val) ∧ ∀ v : K,(e.symm v).val=G v.val) ∧
      (∃ e : O≃ₜ O,(∀ v : O,(e v).val=F v.val) ∧ ∀ v : O,(e.symm v).val=G v.val) ∧
      (∃ e : C≃ₜ C,(∀ v : C,(e v).val=F v.val) ∧ ∀ v : C,(e.symm v).val=G v.val) ∧
      (∀ x₁∈C,∀ y₁∈C,∀ z₁∈C,x₁≠y₁→y₁≠z₁→x₁≠z₁→
        (0<nativeHofer76ActualRealCCWArea (F x₁) (F y₁) (F z₁)↔0<nativeHofer76ActualRealCCWArea x₁ y₁ z₁)) ∧
      ∃ a b c e : ℂ,a*e-b*c≠0 ∧ ∀ w∈K,c*Complex.equivRealProdCLM.symm w+e≠0 ∧ Complex.equivRealProdCLM.symm (F w)=(a*Complex.equivRealProdCLM.symm w+b)/(c*Complex.equivRealProdCLM.symm w+e) := by
  have hC (v : P) (hv : v∈C) : Complex.normSq (Complex.equivRealProdCLM.symm v)=1 := by
    change nativeHoferRadiusSq v=(1:ℝ)^2 at hv
    simpa only [native_hofer_76_original_radiusSq_eq_complex,one_pow] using hv
  obtain ⟨d,β,hd,hxF,hyF,hzF,hxG,hyG,hzG⟩ :=
    actual_native_hofer_76_complex_three_ccw_marks_normalize_both_ways (Complex.equivRealProdCLM.symm x) (Complex.equivRealProdCLM.symm y) (Complex.equivRealProdCLM.symm z)
      (hC x hx) (hC y hy) (hC z hz) ((native_hofer_76_original_real_ccw_area_eq_complex x y z) ▸ hccw)
  let p := Complex.equivRealProdCLM.symm x
  have hp : Complex.normSq p=1 := hC x hx
  let F := nativeHofer76RealNormalize p d β
  let G := nativeHofer76RealDenormalize p d β
  obtain ⟨⟨hFK,hFO,hFC⟩,⟨hGK,hGO,hGC⟩⟩ := native_hofer_76_real_normalizing_maps_preserve_literal_radial_conditions hp hd β
  have hCK : C⊆K := fun v hv=>le_of_eq (show nativeHoferRadiusSq v=(1:ℝ)^2 from hv)
  have hX : F x=(1,0) := congrArg (fun w : ℂ=>ℰ w) hxF
  have hY : F y=(0,1) := congrArg (fun w : ℂ=>ℰ w) hyF
  have hNeg : ℰ (-1:ℂ)=((-1,0):P) := by
    apply Prod.ext
    · change ((-1:ℂ).re)=(-1:ℝ)
      norm_num
    · change ((-1:ℂ).im)=(0:ℝ)
      norm_num
  have hZ : F z=(-1,0) := (congrArg (fun w : ℂ=>ℰ w) hzF).trans hNeg
  have hXG : G (1,0)=x := (congrArg (fun w : ℂ=>ℰ w) hxG).trans (Complex.equivRealProdCLM.apply_symm_apply x)
  have hYG : G (0,1)=y := (congrArg (fun w : ℂ=>ℰ w) hyG).trans (Complex.equivRealProdCLM.apply_symm_apply y)
  have hZin : Complex.equivRealProdCLM.symm ((-1,0):P)=(-1:ℂ) :=
    Complex.equivRealProdCLM.injective ((Complex.equivRealProdCLM.apply_symm_apply ((-1,0):P)).trans hNeg.symm)
  have hZG : G (-1,0)=z := by
    simp only [G,nativeHofer76RealDenormalize,hZin]
    exact (congrArg (fun w : ℂ=>ℰ w) hzG).trans (Complex.equivRealProdCLM.apply_symm_apply z)
  refine ⟨d,β,hd,hX,hY,hZ,hXG,hYG,hZG,
    native_hofer_76_actual_real_restrict_homeomorph hp hd β K subset_rfl hFK hGK,
    native_hofer_76_actual_real_restrict_homeomorph hp hd β O (native_hofer_round_disk_subset_closed 1) hFO hGO,
    native_hofer_76_actual_real_restrict_homeomorph hp hd β C hCK hFC hGC,?_,
    native_hofer_76_actual_real_normalize_is_true_mobius_fraction hp hd β⟩
  intro x₁ hx₁ y₁ hy₁ z₁ hz₁ hxy hyz hxz
  rw [native_hofer_76_original_real_ccw_area_eq_complex,native_hofer_76_original_real_ccw_area_eq_complex x₁ y₁ z₁]
  simp only [nativeHofer76RealNormalize,ContinuousLinearEquiv.symm_apply_apply]
  exact native_hofer_76_true_complex_normalize_preserves_ccw hp hd β (hC x₁ hx₁) (hC y₁ hy₁) (hC z₁ hz₁)
    (fun h=>hxy (Complex.equivRealProdCLM.symm.injective h)) (fun h=>hyz (Complex.equivRealProdCLM.symm.injective h)) (fun h=>hxz (Complex.equivRealProdCLM.symm.injective h))

#print axioms native_hofer_76_real_normalizing_maps_preserve_literal_radial_conditions
#print axioms native_hofer_76_actual_real_continuous_inverse_maps_on_true_closed_disk
#print axioms native_hofer_76_actual_real_normalize_is_true_mobius_fraction
#print axioms actual_native_hofer_76_three_ccw_true_boundary_marks_have_real_disk_automorphism
end CannasHarness.Smooth.Ch11HoferNativeBubble
