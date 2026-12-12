import CannasHarness.Chapter28SelectedIntegralSurjectivity
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Literal original real normal map, ambient affine square-modulus
moment, and its restriction to the actual real kernel. Native dual
annihilator gives the actual zero-level/feasible covector equivalence;
no supplied level parametrization or reduction witness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set Module
namespace CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) (s : Finset I)

/-- Actual real map with unchanged original D-valued normal columns. -/
def actualOriginalRealNormalMap : (s→ℝ)→ₗ[ℝ]D where
  toFun v := ∑i,v i•(normal i.val).val
  map_add' a b := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a v := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_smul,Finset.smul_sum]

/-- Ambient moment sign: lambda_i=c_i-|z_i|^2/2. -/
def actualAffineAmbientMoment (z : s→ℂ) : Module.Dual ℝ (s→ℝ) where
  toFun v := ∑i,v i*(bounds i.val-Complex.normSq (z i)/2)
  map_add' a b := by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a v := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
    Finset.mul_sum,mul_assoc]

/-- The literal restriction to ker(original REAL normal map). -/
def actualRestrictedKernelMoment (z : s→ℂ) :
    Module.Dual ℝ (actualOriginalRealNormalMap Gamma normal s).ker :=
  (actualAffineAmbientMoment bounds s z).comp (actualOriginalRealNormalMap Gamma normal s).ker.subtype

theorem actualOriginalRealNormalMap_unit (i : s) :
    actualOriginalRealNormalMap Gamma normal s ((Pi.basisFun ℝ s) i)=(normal i.val).val := by
  classical
  simp [actualOriginalRealNormalMap,Pi.basisFun_apply,Pi.single_apply,ite_smul]

theorem actualAffineAmbientMoment_unit (z : s→ℂ) (i : s) :
    actualAffineAmbientMoment bounds s z ((Pi.basisFun ℝ s) i)=bounds i.val-Complex.normSq (z i)/2 := by
  classical
  simp [actualAffineAmbientMoment,Pi.basisFun_apply,Pi.single_apply,ite_mul]

variable [FiniteDimensional ℝ D]

/-- Native range(dual F)=ann(ker F), applied to the actual original F.
No surjective or injective level-parametrization witness is input. -/
theorem actual_restricted_zero_iff_original_covector (z : s→ℂ) :
    actualRestrictedKernelMoment Gamma normal bounds s z=0 ↔
    ∃q : D→L[ℝ]ℝ,∀i : s,Complex.normSq (z i)=2*(bounds i.val-q (normal i.val).val) := by
  constructor
  · intro hz
    have hAnn : actualAffineAmbientMoment bounds s z∈
        (actualOriginalRealNormalMap Gamma normal s).ker.dualAnnihilator := by
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro v hv
      have h := congrArg (fun f : Module.Dual ℝ (actualOriginalRealNormalMap Gamma normal s).ker ↦ f ⟨v,hv⟩) hz
      exact h
    have hRange : actualAffineAmbientMoment bounds s z∈
        (actualOriginalRealNormalMap Gamma normal s).dualMap.range := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
      exact hAnn
    obtain ⟨q,hq⟩ := hRange
    refine ⟨q.toContinuousLinearMap,?_⟩
    intro i
    have hi := congrArg (fun f : Module.Dual ℝ (s→ℝ) ↦ f ((Pi.basisFun ℝ s) i)) hq
    change q (actualOriginalRealNormalMap Gamma normal s ((Pi.basisFun ℝ s) i))=
      actualAffineAmbientMoment bounds s z ((Pi.basisFun ℝ s) i) at hi
    rw [actualOriginalRealNormalMap_unit,actualAffineAmbientMoment_unit] at hi
    change Complex.normSq (z i)=2*(bounds i.val-q (normal i.val).val)
    linarith
  · rintro ⟨q,hq⟩
    have hValue (i : s) : bounds i.val-Complex.normSq (z i)/2=q (normal i.val).val := by
      linarith [hq i]
    have hEq : actualAffineAmbientMoment bounds s z=
        (actualOriginalRealNormalMap Gamma normal s).dualMap q.toLinearMap := by
      ext v
      change (∑i,v i*(bounds i.val-Complex.normSq (z i)/2))=
        q (∑i,v i•(normal i.val).val)
      rw [map_sum]
      simp only [map_smul,smul_eq_mul,hValue]
    ext v
    change actualAffineAmbientMoment bounds s z v.val=0
    rw [hEq]
    change q (actualOriginalRealNormalMap Gamma normal s v.val)=0
    have hv : actualOriginalRealNormalMap Gamma normal s v.val=0 := v.property
    rw [hv,map_zero]

theorem actual_restricted_zero_iff_feasible_covector
    (P : Set (D→L[ℝ]ℝ))
    (hP : P=selectedHalfspaceCarrier (actualOriginalNormalEvaluation Gamma normal) bounds s)
    (z : s→ℂ) :
    actualRestrictedKernelMoment Gamma normal bounds s z=0 ↔
    ∃q∈P,∀i : s,Complex.normSq (z i)=2*(bounds i.val-q (normal i.val).val) := by
  rw [actual_restricted_zero_iff_original_covector]
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨q,?_,hq⟩
    rw [hP]
    intro i hi
    change q (normal i).val≤bounds i
    have hn := Complex.normSq_nonneg (z ⟨i,hi⟩)
    have he := hq ⟨i,hi⟩
    nlinarith
  · rintro ⟨q,_,hq⟩
    exact ⟨q,hq⟩

omit [FiniteDimensional ℝ D] in
/-- Actual complex zeros are exactly the complete selected active
supports at the obtained original moment covector. -/
theorem actual_zero_coordinate_iff_active (z : s→ℂ) (q : D→L[ℝ]ℝ)
    (hq : ∀i : s,Complex.normSq (z i)=2*(bounds i.val-q (normal i.val).val)) (i : s) :
    z i=0 ↔ q (normal i.val).val=bounds i.val := by
  constructor
  · intro hi
    have h := hq i
    rw [hi,Complex.normSq_zero] at h
    linarith
  · intro hi
    apply Complex.normSq_eq_zero.mp
    rw [hq i,hi,sub_self,mul_zero]

/-- A genuine point of the complex level from any feasible covector. -/
def actualMomentLevelPoint (q : D→L[ℝ]ℝ) : s→ℂ :=
  fun i ↦ (Real.sqrt (2*(bounds i.val-q (normal i.val).val)) : ℂ)

omit [FiniteDimensional ℝ D] in
theorem actualMomentLevelPoint_squared_norm (q : D→L[ℝ]ℝ)
    (hq : ∀i∈s,q (normal i).val≤bounds i) (i : s) :
    Complex.normSq (actualMomentLevelPoint Gamma normal bounds s q i)=2*(bounds i.val-q (normal i.val).val) := by
  change Complex.normSq (Real.sqrt (2*(bounds i.val-q (normal i.val).val)) : ℂ)=_
  rw [Complex.normSq_ofReal]
  exact Real.mul_self_sqrt (by linarith [hq i.val i.property])

theorem actualMomentLevelPoint_restricted_zero (q : D→L[ℝ]ℝ)
    (hq : ∀i∈s,q (normal i).val≤bounds i) :
    actualRestrictedKernelMoment Gamma normal bounds s (actualMomentLevelPoint Gamma normal bounds s q)=0 :=
  (actual_restricted_zero_iff_original_covector Gamma normal bounds s _).mpr
    ⟨q,actualMomentLevelPoint_squared_norm Gamma normal bounds s q hq⟩

end CannasHarness.Chapter29AffineKernelMomentZero
