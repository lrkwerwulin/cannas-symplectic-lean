import CannasHarness.Chapter28ActualStockRelativeIntegralTransition
import CannasHarness.Chapter28ActualBookMarkedMomentCoframe

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter28ActualStockFreeComplementTransition
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualStockMonomialComposition
open CannasHarness.Chapter28ActualStockRelativeIntegralTransition

variable {N I J I' J' : Type} [Fintype N] [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
local notation "Iʲ" => 𝓘(ℝ,CircleProductModel J)
local notation "Iʲ'" => 𝓘(ℝ,CircleProductModel J')
local notation "Iⁱ'" => 𝓘(ℝ,CircleProductModel I')

def actualStockFreeTransition
    (B : Basis (I⊕J) ℤ (N→ℤ)) (C : Basis (I'⊕J') ℤ (N→ℤ)) : (J→Circle)→*(J'→Circle) :=
  integerTorusHom (fun j' j↦C.repr (B (Sum.inr j)) (Sum.inr j'))

def actualStockActiveCorrection
    (B : Basis (I⊕J) ℤ (N→ℤ)) (C : Basis (I'⊕J') ℤ (N→ℤ)) : (J→Circle)→*(I'→Circle) :=
  integerTorusHom (fun i' j↦C.repr (B (Sum.inr j)) (Sum.inl i'))

omit [Fintype N] [Fintype I] [Fintype I'] in
theorem actualStockFreeTransition_contMDiff
    (B : Basis (I⊕J) ℤ (N→ℤ)) (C : Basis (I'⊕J') ℤ (N→ℤ)) :
    letI := standardCircleProductChartedSpace J
    letI := standardCircleProductChartedSpace J'
    ContMDiff Iʲ Iʲ' ∞ (actualStockFreeTransition B C) :=
  integerTorusHom_smooth _

omit [Fintype N] [Fintype I] [Fintype J'] in
theorem actualStockActiveCorrection_contMDiff
    (B : Basis (I⊕J) ℤ (N→ℤ)) (C : Basis (I'⊕J') ℤ (N→ℤ)) :
    letI := standardCircleProductChartedSpace J
    letI := standardCircleProductChartedSpace I'
    ContMDiff Iʲ Iⁱ' ∞ (actualStockActiveCorrection B C) :=
  integerTorusHom_smooth _

omit [Fintype N] in
/-- Literal block triangular change of two full marks when exactly
the same actual active primitive columns are used. The new free
coordinates need not be the same, and the active correction is
generally nonconstant. -/
theorem actualStockRelativeMark_sum_blocks
    (B : Basis (I⊕J) ℤ (N→ℤ)) (C : Basis (I'⊕J') ℤ (N→ℤ))
    (e:I'≃I) (h:∀i':I',C (Sum.inl i')=B (Sum.inl (e i'))) (a:I→Circle) (l:J→Circle) :
    actualStockRelativeMark B C (Sum.elim a l)=
      Sum.elim (actualStockActiveCorrection B C l*(fun i'↦a (e i'))) (actualStockFreeTransition B C l) := by
  classical
  have hCol (i:I) : B (Sum.inl i)=C (Sum.inl (e.symm i)) := by rw [h,e.apply_symm_apply]
  change integerTorusHom (fun k' k↦C.repr (B k) k') (Sum.elim a l)=_
  rw [actualStockMonomial_sum_elim]
  funext k
  cases k with
  | inl i' =>
    change (∏ i:I,a i^C.repr (B (Sum.inl i)) (Sum.inl i')) *
        actualStockActiveCorrection B C l i' =
      actualStockActiveCorrection B C l i' * a (e i')
    rw [mul_comm]
    congr 1
    rw [Finset.prod_eq_single (e i')]
    · rw [←h i',Basis.repr_self_apply,if_pos rfl,zpow_one]
    · intro i _ hi
      rw [hCol,Basis.repr_self_apply,if_neg,zpow_zero]
      intro he
      exact hi (e.symm_apply_eq.mp (Sum.inl.inj he))
    · simp
  | inr j' =>
    change (∏ i:I,a i^C.repr (B (Sum.inl i)) (Sum.inr j')) *
        actualStockFreeTransition B C l j' =
      actualStockFreeTransition B C l j'
    have hZ (i:I) : C.repr (B (Sum.inl i)) (Sum.inr j')=0 := by
      rw [hCol,Basis.repr_self_apply]; simp
    simp only [hZ,zpow_zero,Finset.prod_const_one,one_mul]

omit [Fintype N] in
theorem actualStockFreeTransition_inverse
    (B : Basis (I⊕J) ℤ (N→ℤ)) (C : Basis (I'⊕J') ℤ (N→ℤ))
    (e:I'≃I) (h:∀i':I',C (Sum.inl i')=B (Sum.inl (e i'))) (l:J→Circle) :
    actualStockFreeTransition C B (actualStockFreeTransition B C l)=l := by
  have h' (i:I) : B (Sum.inl i)=C (Sum.inl (e.symm i)) := by rw [h,e.apply_symm_apply]
  have hh := actualStockRelativeMark_inverse B C (Sum.elim (1:I→Circle) l)
  rw [actualStockRelativeMark_sum_blocks B C e h,actualStockRelativeMark_sum_blocks C B e.symm h'] at hh
  exact congrArg (fun g:(I⊕J)→Circle↦fun j:J↦g (Sum.inr j)) hh

/-- Genuine smooth group isomorphism on the free tori. Both
directions are the independently computed integer free blocks;
injectivity/surjectivity are consequences of the marked transition. -/
def actualStockFreeTransitionIso
    (B : Basis (I⊕J) ℤ (N→ℤ)) (C : Basis (I'⊕J') ℤ (N→ℤ))
    (e:I'≃I) (h:∀i':I',C (Sum.inl i')=B (Sum.inl (e i'))) : (J→Circle)≃*(J'→Circle) where
  toFun := actualStockFreeTransition B C
  invFun := actualStockFreeTransition C B
  left_inv := actualStockFreeTransition_inverse B C e h
  right_inv := actualStockFreeTransition_inverse C B e.symm (fun i↦by rw [h,e.apply_symm_apply])
  map_mul' := map_mul _

/-- The actual ambient action element agrees for every free and
active angle, with the genuine compensating active phase. This
statement cannot be derived by merely comparing free dimensions. -/
theorem actualStockMark_changes_complement
    (B : Basis (I⊕J) ℤ (N→ℤ)) (C : Basis (I'⊕J') ℤ (N→ℤ))
    (e:I'≃I) (h:∀i':I',C (Sum.inl i')=B (Sum.inl (e i'))) (a:I→Circle) (l:J→Circle) :
    actualBookStockFreeMonomial B l *integerTorusHom (fun n i↦B (Sum.inl i) n) a=
    actualBookStockFreeMonomial C (actualStockFreeTransitionIso B C e h l) *
      integerTorusHom (fun n i'↦C (Sum.inl i') n) (actualStockActiveCorrection B C l*(fun i'↦a (e i'))) := by
  have hh := actualStockRelativeMark_ambient B C (Sum.elim a l)
  rw [actualStockRelativeMark_sum_blocks B C e h,actualStockMonomial_sum_elim,actualStockMonomial_sum_elim] at hh
  change _ *actualBookStockFreeMonomial C (actualStockFreeTransition B C l)=
    _ *actualBookStockFreeMonomial B l at hh
  exact (mul_comm _ _).trans (hh.symm.trans (mul_comm _ _))

#print axioms actualStockRelativeMark_sum_blocks
#print axioms actualStockFreeTransitionIso
#print axioms actualStockMark_changes_complement
end CannasHarness.Chapter28ActualStockFreeComplementTransition
