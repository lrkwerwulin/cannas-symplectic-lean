import CannasHarness.Chapter28ActualSameImageActiveMark

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.RawActualSameImageActiveMark
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSameImageActiveMark
open CannasHarness.Chapter28ActiveIntegralSpansMatch
open CannasHarness.Chapter28ActualNativeIntegralSupportBridge

abbrev N := Unit⊕Unit
abbrev a : N := Sum.inl ()
abbrev b : N := Sum.inr ()

def shearEquiv : (N→ℤ)≃ₗ[ℤ](N→ℤ) where
  toFun f i := match i with
    | Sum.inl _ => f a+f b
    | Sum.inr _ => f b
  invFun f i := match i with
    | Sum.inl _ => f a-f b
    | Sum.inr _ => f b
  left_inv f := by funext i; cases i with | inl i => cases i; exact add_sub_cancel_right _ _ | inr i => cases i; rfl
  right_inv f := by funext i; cases i with | inl i => cases i; exact sub_add_cancel _ _ | inr i => cases i; rfl
  map_add' f g := by
    funext i
    cases i with
    | inl _ => change (f a+g a)+(f b+g b)=(f a+f b)+(g a+g b); abel
    | inr _ => rfl
  map_smul' s f := by
    funext i
    cases i with
    | inl _ => change s*(f a)+s*(f b)=s*((f a)+(f b)); exact (mul_add s _ _).symm
    | inr _ => rfl

def B : Basis N ℤ (N→ℤ) := Pi.basisFun ℤ N
def B' : Basis N ℤ (N→ℤ) := B.map shearEquiv

theorem trueActive : B' a=B a := by
  rw [B',Basis.map_apply]
  funext i
  cases i with
  | inl i => cases i; change B a a+B a b=B a a; simp [B,Pi.basisFun_apply]
  | inr i => cases i; rfl

/-- A truly different integral free complement does not alter the
active column. In this independent check the new free column is
(1,1), not (0,1); all integrality and positivity inputs refer to
the actual two basis maps. -/
theorem independentShearedMarks :
    B' b≠B b ∧ ∃ e:Unit≃Unit,∀i:Unit,B' (Sum.inl i)=B (Sum.inl (e i)) := by
  constructor
  · intro h
    have hh := congrFun h a
    change B b a+B b b=B b a at hh
    simp [B,Pi.basisFun_apply] at hh
  · apply actualMarkedActiveIntegralColumns_same B B'
    · intro i j; cases i; cases j
      rw [trueActive,Basis.repr_self_apply]
      decide
    · intro i j; cases i; cases j
      rw [←trueActive,Basis.repr_self_apply]
      decide
    · intro i j; cases i; cases j
      rw [trueActive,Basis.repr_self_apply,if_pos rfl]
      norm_num
    · intro i j; cases i; cases j
      rw [←trueActive,Basis.repr_self_apply,if_pos rfl]
      norm_num

/-- Exact stock period readout on the literal integer vector (2,3). -/
theorem actualNativePeriodTwoThree :
    (actualBookMarkedNativeBasis (Pi.basisFun ℝ N)).repr
      (actualStockPeriodExponentialJet (realIntegerLatticePoint (fun k:N↦
        match k with | Sum.inl _ => 2 | Sum.inr _ => 3))) b=3 := by
  apply (actualStockPeriodJet_repr_integral_coordinates B (Pi.basisFun ℝ N) ?_ _ b).trans
  · simp [B,Pi.basisFun_repr]
  · intro k
    funext n
    change ((B k n:ℤ):ℝ)=Pi.basisFun ℝ N k n
    simp [B,Pi.basisFun_apply,Pi.single_apply]

#print axioms independentShearedMarks
#print axioms actualNativePeriodTwoThree
end CannasHarness.RawActualSameImageActiveMark
