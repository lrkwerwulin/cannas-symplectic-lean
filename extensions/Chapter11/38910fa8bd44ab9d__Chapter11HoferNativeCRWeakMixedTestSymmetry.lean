import CannasHarness.Chapter11HoferNativeReflectedCRWeakDifferentiated

/-! Mixed derivatives are exchanged only on genuine C² scalar
tests. The same W-valued weak firsts and Hessian are kept fixed,
and no almost-everywhere uniqueness of representatives is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 600000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P

theorem native_hofer_CR_C2_test_partial
    (φ : P→ℝ) (hφ : ContDiff ℝ 2 φ) (e : P) :
    ContDiff ℝ 1 (fun z=>fderiv ℝ φ z e) ∧
      tsupport (fun z=>fderiv ℝ φ z e)⊆tsupport φ :=
  ⟨(hφ.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const,tsupport_fderiv_apply_subset ℝ e⟩

theorem native_hofer_CR_C2_test_mixed_pointwise
    (φ : P→ℝ) (hφ : ContDiff ℝ 2 φ) (e d z : P) :
    fderiv ℝ (fun x=>fderiv ℝ φ x d) z e=
      fderiv ℝ (fun x=>fderiv ℝ φ x e) z d := by
  have hD := (hφ.fderiv_right (m:=1) (by norm_num)).differentiable one_ne_zero z
  have hDer (w : P) : fderiv ℝ (fun x=>fderiv ℝ φ x w) z=
      (fderiv ℝ (fderiv ℝ φ) z).flip w := by
    have h := hD.hasFDerivAt.clm_apply (hasFDerivAt_const w z)
    simpa only [ContinuousLinearMap.comp_zero,zero_add] using h.fderiv
  rw [hDer d,hDer e]
  exact (hφ.contDiffAt (x:=z)).isSymmSndFDerivAt (by norm_num) e d

theorem native_hofer_CR_same_weak_Hessian_mixed_test_symmetry
    (μ : Measure P) (f : P→W) (H : Fin 2→Fin 2→P→W) (S : Set P)
    (hFirst : ∀ (i : Fin 2) (ψ : P→ℝ),ContDiff ℝ 1 ψ→tsupport ψ⊆S→
      NativeHoferCRWeakVectorTestIdentity μ f (nativeHoferCRWeakFirst f i) ψ (nativeHoferCRWeakAxis i))
    (hSecond : ∀ (i j : Fin 2) (ψ : P→ℝ),ContDiff ℝ 1 ψ→tsupport ψ⊆S→
      NativeHoferCRWeakVectorTestIdentity μ (nativeHoferCRWeakFirst f i) (H i j) ψ (nativeHoferCRWeakAxis j))
    (φ : P→ℝ) (hφ : ContDiff ℝ 2 φ) (hS : tsupport φ⊆S) (i j : Fin 2) :
    Integrable (fun z=>φ z • H i j z) μ ∧ Integrable (fun z=>φ z • H j i z) μ ∧
      (∫ z,φ z • H i j z ∂μ)=∫ z,φ z • H j i z ∂μ := by
  let a := nativeHoferCRWeakAxis i
  let b := nativeHoferCRWeakAxis j
  let dφ (k : Fin 2) := fun z=>fderiv ℝ φ z (nativeHoferCRWeakAxis k)
  have h2 (k l : Fin 2) := hSecond k l φ (hφ.of_le (by norm_num)) hS
  have h1 (k l : Fin 2) := hFirst k (dφ l)
    (native_hofer_CR_C2_test_partial φ hφ (nativeHoferCRWeakAxis l)).1
    ((native_hofer_CR_C2_test_partial φ hφ (nativeHoferCRWeakAxis l)).2.trans hS)
  have hTest (k l : Fin 2) :
      (∫ z,φ z • H k l z ∂μ)=∫ z,fderiv ℝ (dφ l) z (nativeHoferCRWeakAxis k) • f z ∂μ := by
    calc
      _=-(∫ z,dφ l z • nativeHoferCRWeakFirst f k z ∂μ) := (h2 k l).2.2
      _=-(-(∫ z,fderiv ℝ (dφ l) z (nativeHoferCRWeakAxis k) • f z ∂μ)) :=
        congrArg Neg.neg (h1 k l).2.2
      _=_ := neg_neg _
  refine ⟨(h2 i j).1,(h2 j i).1,(hTest i j).trans ?_⟩
  refine (integral_congr_ae (Eventually.of_forall fun z=>?_)).trans (hTest j i).symm
  exact congrArg (fun s : ℝ=>s • f z) (native_hofer_CR_C2_test_mixed_pointwise φ hφ a b z)

#print axioms native_hofer_CR_C2_test_mixed_pointwise
#print axioms native_hofer_CR_same_weak_Hessian_mixed_test_symmetry
end CannasHarness.Smooth.Ch11HoferNativeBoundary
