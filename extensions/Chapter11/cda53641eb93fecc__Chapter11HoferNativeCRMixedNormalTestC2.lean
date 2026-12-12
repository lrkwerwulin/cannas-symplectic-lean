import CannasHarness.Chapter11HoferNativeReflectedCRActualTangentialWeakThird
import CannasHarness.Chapter11HoferNativeCRWeakMixedTestSymmetry

/-! Exchange the two differentiations on a genuine C² test.
The real Hs, Ht and the already known tangential weak derivative of
Hs are not changed or assumed classically differentiable. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15500000
set_option synthInstance.maxHeartbeats 850000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P

theorem native_hofer_CR_true_weak_s_t_test_exchange_C2
    (μ : Measure P) (S : Set P) (q Hs Ht : P→W)
    (hs : ∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆S→
      NativeHoferCRWeakVectorTestIdentity μ q Hs φ domainS)
    (ht : ∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆S→
      NativeHoferCRWeakVectorTestIdentity μ q Ht φ domainT)
    (φ : P→ℝ) (hφ : ContDiff ℝ 2 φ) (hS : tsupport φ⊆S) :
    (∫ z,fderiv ℝ φ z domainT • Hs z ∂μ)=∫ z,fderiv ℝ φ z domainS • Ht z ∂μ := by
  let ds := fun z=>fderiv ℝ φ z domainS
  let dt := fun z=>fderiv ℝ φ z domainT
  have hds := native_hofer_CR_C2_test_partial φ hφ domainS
  have hdt := native_hofer_CR_C2_test_partial φ hφ domainT
  have hS' := hs dt hdt.1 (hdt.2.trans hS)
  have hT' := ht ds hds.1 (hds.2.trans hS)
  calc
    _= -(∫ z,fderiv ℝ dt z domainS • q z ∂μ) := hS'.2.2
    _= -(∫ z,fderiv ℝ ds z domainT • q z ∂μ) := by
      congr 1
      exact integral_congr_ae (ae_of_all _ (fun z=>congrArg (fun c : ℝ=>c • q z)
        (native_hofer_CR_C2_test_mixed_pointwise φ hφ domainS domainT z)))
    _=_ := hT'.2.2.symm

theorem native_hofer_CR_actual_mixed_normal_weak_test_C2
    (μ : Measure P) (S : Set P) (q Hs Ht Gs : P→W)
    (hs : ∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆S→NativeHoferCRWeakVectorTestIdentity μ q Hs φ domainS)
    (ht : ∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆S→NativeHoferCRWeakVectorTestIdentity μ q Ht φ domainT)
    (hg : ∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆S→NativeHoferCRWeakVectorTestIdentity μ Hs Gs φ domainT)
    (φ : P→ℝ) (hφ : ContDiff ℝ 2 φ) (hS : tsupport φ⊆S) :
    NativeHoferCRWeakVectorTestIdentity μ Ht Gs φ domainS := by
  have hgt := hg φ (hφ.of_le (by norm_num)) hS
  have hds := native_hofer_CR_C2_test_partial φ hφ domainS
  have hi := (ht (fun z=>fderiv ℝ φ z domainS) hds.1 (hds.2.trans hS)).1
  exact ⟨hgt.1,hi,hgt.2.2.trans (congrArg Neg.neg
    (native_hofer_CR_true_weak_s_t_test_exchange_C2 μ S q Hs Ht hs ht φ hφ hS))⟩

#print axioms native_hofer_CR_true_weak_s_t_test_exchange_C2
#print axioms native_hofer_CR_actual_mixed_normal_weak_test_C2
end CannasHarness.Smooth.Ch11HoferNativeBoundary
