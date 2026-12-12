import CannasHarness.Chapter11HoferNativeCylindricalAlmostComplex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Pointwise exact criterion for a genuine height-zero two-plane
in the cylindrical complex lift of a three-dimensional contact
fiber, including failure at a characteristic singularity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000
noncomputable section
open Function
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def nativeZeroHeightPlane (W : Submodule ℝ E) : Submodule ℝ (ℝ×E) :=
  W.map (LinearMap.inr ℝ ℝ E)

theorem native_zero_height_plane_mem (W : Submodule ℝ E) (v : ℝ×E) :
    v∈nativeZeroHeightPlane W ↔ v.1=0 ∧ v.2∈W := by
  constructor
  · intro hv
    obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp hv
    rw [←he]
    exact ⟨rfl,hw⟩
  · rintro ⟨h0,hW⟩
    exact Submodule.mem_map.mpr ⟨v.2,hW,Prod.ext h0.symm rfl⟩

theorem native_zero_height_plane_finrank (W : Submodule ℝ E) :
    Module.finrank ℝ (nativeZeroHeightPlane W)=Module.finrank ℝ W :=
  (Submodule.equivMapOfInjective (LinearMap.inr ℝ ℝ E)
    (fun _ _ h=>congrArg Prod.snd h) W).finrank_eq.symm

private theorem native_nonzero_real_covector_rank {X : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] (a : X→ₗ[ℝ]ℝ) (ha : ∃ x,a x≠0) :
    1+Module.finrank ℝ a.ker=Module.finrank ℝ X := by
  obtain ⟨v,hv⟩ := ha
  have hsurj : Surjective a := by
    intro t
    refine ⟨(t/a v) • v,?_⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]
  have h := a.finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr hsurj,finrank_top,Module.finrank_self] at h

variable [FiniteDimensional ℝ E]

private theorem native_characteristic_line_no_complex_eigenvector
    (a : E→L[ℝ]ℝ) (J : E→L[ℝ]E) (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W=2) (hReg : ∃ w∈W,a w≠0)
    (hJ : ∀ v,a v=0→a (J v)=0) (hJ₂ : ∀ v,a v=0→J (J v)=-v)
    (y : E) (hy : y∈W) (hya : a y=0) (hyJ : J y∈W) : y=0 := by
  let aW : W→ₗ[ℝ]ℝ := a.toLinearMap.comp W.subtype
  have hAW : ∃ w : W,aW w≠0 := by
    obtain ⟨w,hw,hwa⟩ := hReg
    exact ⟨⟨w,hw⟩,hwa⟩
  have hK : Module.finrank ℝ aW.ker=1 := by
    have h := native_nonzero_real_covector_rank aW hAW
    omega
  by_contra hy0
  let Y : aW.ker := ⟨⟨y,hy⟩,hya⟩
  let JY : aW.ker := ⟨⟨J y,hyJ⟩,hJ y hya⟩
  have hY : Y≠0 := fun h=>hy0 (congrArg (fun z : aW.ker=>((z:W):E)) h)
  obtain ⟨t,ht⟩ := (finrank_eq_one_iff_of_nonzero' Y hY).mp hK JY
  have hEig : t • y=J y := congrArg (fun z : aW.ker=>((z:W):E)) ht
  have hSq : J (J y)=(t*t) • y := calc
    _ = J (t • y) := congrArg J hEig.symm
    _ = t • J y := J.map_smul t y
    _ = _ := by rw [←hEig,smul_smul]
  have hZero : (t*t+1) • y=0 := by
    rw [add_smul,one_smul,←hSq,hJ₂ y hya,neg_add_cancel]
  have hz := (smul_eq_zero.mp hZero).resolve_right hy0
  nlinarith

/-- In dimension three, the actual height slice has a complementary
J-image iff the contact covector is nonzero on that disk tangent
plane. This is a sharp pointwise criterion, not a boundary estimate. -/
theorem native_cylindrical_height_slice_compl_iff
    (a : E→L[ℝ]ℝ) (r : E) (J : E→L[ℝ]E) (W : Submodule ℝ E)
    (he : Module.finrank ℝ E=3) (hW : Module.finrank ℝ W=2)
    (hR : a r=1) (hJ : ∀ w,a w=0→a (J w)=0) (hJ₂ : ∀ w,a w=0→J (J w)=-w) :
    IsCompl (nativeZeroHeightPlane W)
      ((nativeZeroHeightPlane W).map (nativeCylindricalJ a r J).toLinearMap) ↔
    ∃ w∈W,a w≠0 := by
  let L := nativeZeroHeightPlane W
  let C := nativeCylindricalJ a r J
  let CJ := L.map C.toLinearMap
  have hCi : Injective C.toLinearMap := native_cylindrical_J_injective a r J hR hJ hJ₂
  have hL : Module.finrank ℝ L=2 := (native_zero_height_plane_finrank W).trans hW
  have hCJ : Module.finrank ℝ CJ=2 :=
    (Submodule.equivMapOfInjective C.toLinearMap hCi L).finrank_eq.symm.trans hL
  have hAmb : Module.finrank ℝ (ℝ×E)=4 := by rw [Module.finrank_prod,Module.finrank_self,he]
  change IsCompl L CJ ↔ ∃ w∈W,a w≠0
  constructor
  · intro hc
    by_contra h
    push Not at h
    have hAK : W≤a.toLinearMap.ker := fun w hw=>LinearMap.mem_ker.mpr (h w hw)
    have hKD : Module.finrank ℝ a.toLinearMap.ker=2 := by
      have hdim := native_nonzero_real_covector_rank a.toLinearMap ⟨r,by change a r≠0; rw [hR]; norm_num⟩
      omega
    have hWK : W=a.toLinearMap.ker := Submodule.eq_of_le_of_finrank_le hAK (by rw [hKD,hW])
    have hSub : CJ≤L := by
      intro w hw
      obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hw
      obtain ⟨h0,hWv⟩ := (native_zero_height_plane_mem W v).mp hv
      obtain ⟨s,y⟩ := v
      change s=0 at h0
      subst s
      have hya : a y=0 := h y hWv
      have hjW : J y∈W := by
        rw [hWK]
        exact LinearMap.mem_ker.mpr (hJ y hya)
      change C (0,y)∈nativeZeroHeightPlane W
      have hC : C (0,y)=(0,J y) := by
        simp [C,native_cylindrical_J_apply,hya]
      rw [hC]
      exact (native_zero_height_plane_mem W _).mpr ⟨rfl,hjW⟩
    have hbot : CJ=⊥ := by
      have hd := hc.disjoint.symm
      rw [disjoint_iff_inf_le,inf_eq_left.mpr hSub] at hd
      exact le_bot_iff.mp hd
    rw [hbot,finrank_bot] at hCJ
    omega
  · intro hReg
    apply (Submodule.isCompl_iff_disjoint L CJ (by rw [hAmb,hL,hCJ])).mpr
    apply Submodule.disjoint_def.mpr
    intro w hw hJw
    obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hJw
    obtain ⟨hv0,hvW⟩ := (native_zero_height_plane_mem W v).mp hv
    obtain ⟨s,y⟩ := v
    change s=0 at hv0
    subst s
    have hw' : C (0,y)∈nativeZeroHeightPlane W := hw
    have hCy : C (0,y)=(-a y,J (y-a y • r)) := by simp [C,native_cylindrical_J_apply]
    rw [hCy] at hw'
    have hyPair := (native_zero_height_plane_mem W _).mp hw'
    have hya : a y=0 := neg_eq_zero.mp hyPair.1
    have hyJ : J y∈W := by simpa only [hya,zero_smul,sub_zero] using hyPair.2
    have hY := native_characteristic_line_no_complex_eigenvector a J W hW hReg hJ hJ₂ y hvW hya hyJ
    change C (0,y)=0
    rw [hY]
    exact map_zero C

#print axioms native_zero_height_plane_mem
#print axioms native_zero_height_plane_finrank
#print axioms native_cylindrical_height_slice_compl_iff
end CannasHarness.Smooth.Ch11HoferNativeBoundary
