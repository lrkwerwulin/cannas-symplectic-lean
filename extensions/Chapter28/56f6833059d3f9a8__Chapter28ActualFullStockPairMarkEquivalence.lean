import CannasHarness.Chapter28ActualStockOverlapPairAction
import CannasHarness.Chapter28ActualStockRelativeIntegralTransition

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
namespace CannasHarness.Chapter28ActualFullStockPairMarkEquivalence
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualStockMonomialComposition
open CannasHarness.Chapter28ActualStockRelativeIntegralTransition

variable {I J I' J' N:Type}
local notation "P" => ((J→Circle)×(I→Circle))
local notation "P'" => ((J'→Circle)×(I'→Circle))
local notation "G" => (N→Circle)

/-- Merge the two independently marked factors in the exact order
of the full integer basis. -/
def actualStockPairMerge (a:P) : (I⊕J)→Circle := Sum.elim a.2 a.1

def actualStockPairSplit (a:(I⊕J)→Circle) : P := (a∘Sum.inr,a∘Sum.inl)

@[simp] theorem actualStockPairMerge_split (a:(I⊕J)→Circle) :
    actualStockPairMerge (actualStockPairSplit a)=a := by
  funext i
  cases i <;> rfl

@[simp] theorem actualStockPairSplit_merge (a:P) :
    actualStockPairSplit (actualStockPairMerge a)=a := rfl

variable [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] [Fintype N]

/-- The original full group-mark map really is the full integer
basis monomial, after the literal active/free reordering. -/
theorem actualStockOverlapPairMark_fullMonomial (B:Basis (I⊕J) ℤ (N→ℤ)) (a:P) :
    actualStockOverlapPairMark B a=integerTorusHom (fun n i↦B i n) (actualStockPairMerge a) := by
  rw [actualStockPairMerge,actualStockMonomial_sum_elim]
  change actualBookStockFreeMonomial B a.1*integerTorusHom (fun n i↦B (Sum.inl i) n) a.2=
    integerTorusHom (fun n i↦B (Sum.inl i) n) a.2*actualBookStockFreeMonomial B a.1
  exact mul_comm _ _

/-- No implicit finite cover or unidentified kernel in the group
mark: these are the original stock group and a true full integral basis. -/
theorem actualStockOverlapPairMark_bijective (B:Basis (I⊕J) ℤ (N→ℤ)) :
    Bijective (actualStockOverlapPairMark B) := by
  classical
  let Q := Pi.basisFun ℤ N
  have hQ : (fun n j↦Q j n)=(fun n j:N↦if n=j then (1:ℤ) else 0) := by
    funext n j
    by_cases h:n=j
    · subst j
      simp [Q,Pi.basisFun_apply]
    · simp [Q,Pi.basisFun_apply,h]
  have hRel (a:P) : actualStockRelativeMark B Q (actualStockPairMerge a)=actualStockOverlapPairMark B a := by
    have h := actualStockRelativeMark_ambient B Q (actualStockPairMerge a)
    rw [hQ,actualStockMonomial_identity] at h
    exact h.trans (actualStockOverlapPairMark_fullMonomial B a).symm
  constructor
  · intro a b h
    have hf : actualStockRelativeMark B Q (actualStockPairMerge a)=
      actualStockRelativeMark B Q (actualStockPairMerge b) := by rw [hRel,hRel,h]
    have h' := congrArg (actualStockRelativeMark Q B) hf
    rw [actualStockRelativeMark_inverse,actualStockRelativeMark_inverse] at h'
    exact (actualStockPairSplit_merge a).symm.trans
      ((congrArg actualStockPairSplit h').trans (actualStockPairSplit_merge b))
  · intro a
    refine ⟨actualStockPairSplit (actualStockRelativeMark Q B a),?_⟩
    rw [← hRel,actualStockPairMerge_split,actualStockRelativeMark_inverse]

/-- Relative changes use the historical exact integer monomial,
not an angle logarithm and not an identification of the two
active sets. -/
def actualStockCrossChartPairPhase (B:Basis (I⊕J) ℤ (N→ℤ)) (C:Basis (I'⊕J') ℤ (N→ℤ)) (a:P) : P' :=
  actualStockPairSplit (actualStockRelativeMark B C (actualStockPairMerge a))

theorem actualStockCrossChartPairPhase_ambient
    (B:Basis (I⊕J) ℤ (N→ℤ)) (C:Basis (I'⊕J') ℤ (N→ℤ)) (a:P) :
    actualStockOverlapPairMark C (actualStockCrossChartPairPhase B C a)=actualStockOverlapPairMark B a := by
  rw [actualStockOverlapPairMark_fullMonomial C,actualStockOverlapPairMark_fullMonomial B,
    actualStockCrossChartPairPhase,actualStockPairMerge_split,actualStockRelativeMark_ambient]

theorem actualStockCrossChartPairPhase_inverse
    (B:Basis (I⊕J) ℤ (N→ℤ)) (C:Basis (I'⊕J') ℤ (N→ℤ)) (a:P) :
    actualStockCrossChartPairPhase C B (actualStockCrossChartPairPhase B C a)=a := by
  apply (actualStockOverlapPairMark_bijective B).1
  rw [actualStockCrossChartPairPhase_ambient,actualStockCrossChartPairPhase_ambient]

#print axioms actualStockOverlapPairMark_fullMonomial
#print axioms actualStockOverlapPairMark_bijective
#print axioms actualStockCrossChartPairPhase_ambient
#print axioms actualStockCrossChartPairPhase_inverse
end CannasHarness.Chapter28ActualFullStockPairMarkEquivalence
