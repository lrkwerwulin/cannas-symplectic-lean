import CannasHarness.Chapter28ActualStockFreeComplementTransition
import CannasHarness.Chapter28ActualNativeFreeCovectorTransition

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8000000
noncomputable section
open Set Function Module
open scoped BigOperators
namespace CannasHarness.RawActualStockFreeComplementTransition
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualStockFreeComplementTransition

abbrev N := Unit⊕Unit
abbrev a : N := Sum.inl ()
abbrev b : N := Sum.inr ()

def twoShear : (N→ℤ)≃ₗ[ℤ](N→ℤ) where
  toFun f i := match i with
    | Sum.inl _ => f a+2*f b
    | Sum.inr _ => f b
  invFun f i := match i with
    | Sum.inl _ => f a-2*f b
    | Sum.inr _ => f b
  left_inv f := by funext i; cases i with | inl i => cases i; exact add_sub_cancel_right _ _ | inr i => cases i; rfl
  right_inv f := by funext i; cases i with | inl i => cases i; exact sub_add_cancel _ _ | inr i => cases i; rfl
  map_add' f g := by
    funext i
    cases i with
    | inl _ => change (f a+g a)+2*(f b+g b)=(f a+2*f b)+(g a+2*g b); ring
    | inr _ => rfl
  map_smul' s f := by
    funext i
    cases i with
    | inl _ => change s*(f a)+2*(s*f b)=s*(f a+2*f b); ring
    | inr _ => rfl

def B : Basis N ℤ (N→ℤ) := Pi.basisFun ℤ N
def C : Basis N ℤ (N→ℤ) := B.map twoShear

theorem sameActive (i:Unit) : C (Sum.inl i)=B (Sum.inl ((Equiv.refl Unit) i)) := by
  cases i
  rw [C,Basis.map_apply]
  funext i
  cases i with
  | inl i => cases i; change B a a+2*B a b=B a a; simp [B,Pi.basisFun_apply]
  | inr i => cases i; rfl

theorem activeCoeff : C.repr (B b) a=(-2:ℤ) := by
  change (Pi.basisFun ℤ N).repr (twoShear.symm (B b)) a=_
  rw [Pi.basisFun_repr]
  change B b a-2*B b b=_
  simp [B,Pi.basisFun_apply]

theorem freeCoeff : C.repr (B b) b=(1:ℤ) := by
  change (Pi.basisFun ℤ N).repr (twoShear.symm (B b)) b=_
  rw [Pi.basisFun_repr]
  change B b b=_
  simp [B,Pi.basisFun_apply]

/-- Literal complement (2,1), active (1,0). Re-marking to the
unshifted complement contributes the genuine inverse square,
while the quotient angular variable does not change. -/
theorem actual_signed_phase_and_free_block (z:Circle) :
    actualStockActiveCorrection B C (fun _↦z) ()=z^(-2:ℤ) ∧
      actualStockFreeTransitionIso B C (Equiv.refl Unit) sameActive (fun _↦z) ()=z := by
  constructor
  · change (∏i:Unit,z^(C.repr (B (Sum.inr i)) (Sum.inl ())))=_
    simp [activeCoeff]
  · change (∏i:Unit,z^(C.repr (B (Sum.inr i)) (Sum.inr ())))=_
    simp [freeCoeff]

theorem same_ambient_for_inverse_square (z w:Circle) :
    actualBookStockFreeMonomial B (fun _↦z)*
        integerTorusHom (fun n (i:Unit)↦B (Sum.inl i) n) (fun _↦w)=
    actualBookStockFreeMonomial C (fun _↦z)*
        integerTorusHom (fun n (i:Unit)↦C (Sum.inl i) n) (fun _↦z^(-2:ℤ)*w) := by
  have h := actualStockMark_changes_complement B C (Equiv.refl Unit) sameActive
    (fun _↦w) (fun _↦z)
  have hz := actual_signed_phase_and_free_block z
  have hF : actualStockFreeTransitionIso B C (Equiv.refl Unit) sameActive (fun _↦z)=fun _ : Unit↦z := by
    funext i; cases i; exact hz.2
  have hA : actualStockActiveCorrection B C (fun _↦z)*(fun _ : Unit↦w)=fun _ : Unit↦z^(-2:ℤ)*w := by
    funext i; cases i; exact congrArg (fun x:Circle↦x*w) hz.1
  rw [hF,hA] at h
  exact h

#print axioms actual_signed_phase_and_free_block
#print axioms same_ambient_for_inverse_square
end CannasHarness.RawActualStockFreeComplementTransition
