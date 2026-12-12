import CannasHarness.Chapter28ActualBookMarkedMomentCoframe
import Mathlib.LinearAlgebra.Basis.SMul

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped BigOperators ComplexConjugate
namespace CannasHarness.Chapter28ActualRawSignedFrameFlip
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe

variable {I J N:Type} [Fintype I] [Fintype J] [Fintype N]

def actualRawActiveIntegralSign (s:I→Bool) : (I⊕J)→ℤˣ
  | Sum.inl i => if s i then -1 else 1
  | Sum.inr _ => 1

def actualRawActiveRealSign (s:I→Bool) : (I⊕J)→ℝˣ
  | Sum.inl i => if s i then -1 else 1
  | Sum.inr _ => 1

def actualRawSignedIntegralBasis (s:I→Bool) (B:Basis (I⊕J) ℤ (N→ℤ)) :
    Basis (I⊕J) ℤ (N→ℤ) := B.unitsSMul (actualRawActiveIntegralSign s)

def actualRawSignedRealBasis (s:I→Bool) (R:Basis (I⊕J) ℝ (N→ℝ)) :
    Basis (I⊕J) ℝ (N→ℝ) := R.unitsSMul (actualRawActiveRealSign s)

omit [Fintype I] [Fintype J] [Fintype N] in
theorem actualRawSignedIntegralBasis_active (s:I→Bool) (B:Basis (I⊕J) ℤ (N→ℤ)) (i:I) :
    actualRawSignedIntegralBasis s B (Sum.inl i)=if s i then -B (Sum.inl i) else B (Sum.inl i) := by
  rw [actualRawSignedIntegralBasis,Basis.unitsSMul_apply,actualRawActiveIntegralSign]
  cases s i <;> simp

omit [Fintype I] [Fintype J] [Fintype N] in
theorem actualRawSignedIntegralBasis_free (s:I→Bool) (B:Basis (I⊕J) ℤ (N→ℤ)) (j:J) :
    actualRawSignedIntegralBasis s B (Sum.inr j)=B (Sum.inr j) := by
  rw [actualRawSignedIntegralBasis,Basis.unitsSMul_apply,actualRawActiveIntegralSign,one_smul]

omit [Fintype I] [Fintype J] [Fintype N] in
theorem actualRawSignedRealBasis_active (s:I→Bool) (R:Basis (I⊕J) ℝ (N→ℝ)) (i:I) :
    actualRawSignedRealBasis s R (Sum.inl i)=if s i then -R (Sum.inl i) else R (Sum.inl i) := by
  rw [actualRawSignedRealBasis,Basis.unitsSMul_apply,actualRawActiveRealSign]
  cases s i <;> simp

omit [Fintype I] [Fintype J] [Fintype N] in
theorem actualRawSignedRealBasis_free (s:I→Bool) (R:Basis (I⊕J) ℝ (N→ℝ)) (j:J) :
    actualRawSignedRealBasis s R (Sum.inr j)=R (Sum.inr j) := by
  rw [actualRawSignedRealBasis,Basis.unitsSMul_apply,actualRawActiveRealSign,one_smul]

omit [Fintype I] [Fintype J] [Fintype N] in
/-- Actual independent signed integer basis change does not replace
the original native real period normalization. -/
theorem actualRawSignedBasis_calibrates (s:I→Bool)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀k:I⊕J,realIntegerLatticePoint (B k)=R k) (k:I⊕J) :
    realIntegerLatticePoint (actualRawSignedIntegralBasis s B k)=actualRawSignedRealBasis s R k := by
  cases k with
  | inl i =>
    rw [actualRawSignedIntegralBasis_active,actualRawSignedRealBasis_active]
    cases h:s i
    · simpa only [h,if_false,Bool.false_eq_true] using hR (Sum.inl i)
    · simp only [if_true]
      funext n
      change ((-(B (Sum.inl i) n:ℤ):ℤ):ℝ)= -R (Sum.inl i) n
      rw [Int.cast_neg,←congrFun (hR (Sum.inl i)) n]
      rfl
  | inr j => rw [actualRawSignedIntegralBasis_free,actualRawSignedRealBasis_free,hR]

def actualRawSignedPhaseFlip (s:I→Bool) : (I→Circle)≃*(I→Circle) where
  toFun a i := if s i then (a i)⁻¹ else a i
  invFun a i := if s i then (a i)⁻¹ else a i
  left_inv a := by funext i; cases h:s i <;> simp [h]
  right_inv a := by funext i; cases h:s i <;> simp [h]
  map_mul' a b := by
    funext i
    change (if s i then (a i*b i)⁻¹ else a i*b i)=
      (if s i then (a i)⁻¹ else a i)*(if s i then (b i)⁻¹ else b i)
    cases s i <;> simp [mul_comm]

omit [Fintype J] in
/-- Signed marked columns and signed circle angles give precisely
the same physical element of the original stock torus. -/
theorem actualRawSignedMonomial_same_physical (s:I→Bool) (B:Basis (I⊕J) ℤ (N→ℤ)) (a:I→Circle) :
    integerTorusHom (fun n i↦actualRawSignedIntegralBasis s B (Sum.inl i) n) a=
      integerTorusHom (fun n i↦B (Sum.inl i) n) (actualRawSignedPhaseFlip s a) := by
  funext n
  apply Finset.prod_congr rfl
  intro i _
  change a i ^ (actualRawSignedIntegralBasis s B (Sum.inl i) n)=
    (if s i then (a i)⁻¹ else a i) ^ B (Sum.inl i) n
  rw [actualRawSignedIntegralBasis_active]
  cases s i
  · rfl
  · change a i^(-(B (Sum.inl i) n))=((a i)⁻¹)^B (Sum.inl i) n
    rw [zpow_neg,inv_zpow]

/-- True real continuous conjugation independently on each
selected complex slice plane, with the unchanged normalization. -/
def actualRawSignedComplexFlip (s:I→Bool) : (I→ℂ)≃L[ℝ](I→ℂ) :=
  ContinuousLinearEquiv.piCongrRight (fun i↦
    if s i then Complex.conjCLE else ContinuousLinearEquiv.refl ℝ ℂ)

omit [Fintype I] [Fintype J] [Fintype N] in
theorem actualRawSignedComplexFlip_apply (s:I→Bool) (w:I→ℂ) (i:I) :
    actualRawSignedComplexFlip s w i=if s i then conj (w i) else w i := by
  cases h:s i <;> simp [actualRawSignedComplexFlip,h]

omit [Fintype I] [Fintype J] [Fintype N] in
theorem actualRawSignedComplexFlip_intertwines (s:I→Bool) (a:I→Circle) (w:I→ℂ) (i:I) :
    actualRawSignedComplexFlip s (fun j↦(a j:ℂ)*w j) i=
      (actualRawSignedPhaseFlip s a i:ℂ)*actualRawSignedComplexFlip s w i := by
  rw [actualRawSignedComplexFlip_apply,actualRawSignedComplexFlip_apply]
  change (if s i then conj ((a i:ℂ)*w i) else (a i:ℂ)*w i)=
    ((if s i then (a i)⁻¹ else a i:Circle):ℂ)*(if s i then conj (w i) else w i)
  cases s i
  · rfl
  · change conj ((a i:ℂ)*w i)=(((a i)⁻¹:Circle):ℂ) * conj (w i)
    rw [map_mul,←Circle.coe_inv_eq_conj]

omit [Fintype I] [Fintype J] [Fintype N] in
theorem actualRawSignedComplexFlip_axis [DecidableEq I] (s:I→Bool) (i:I) (z:ℂ) :
    actualRawSignedComplexFlip s (Pi.single i z)=Pi.single i (if s i then conj z else z) := by
  funext j
  rw [actualRawSignedComplexFlip_apply]
  by_cases h:j=i
  · subst j; simp
  · simp [h]

#print axioms actualRawSignedBasis_calibrates
#print axioms actualRawSignedMonomial_same_physical
#print axioms actualRawSignedComplexFlip_intertwines
#print axioms actualRawSignedComplexFlip_axis
end CannasHarness.Chapter28ActualRawSignedFrameFlip
