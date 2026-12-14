import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! The actual continuous dual of a product and its genuine inverse
restrictions; the order of the phase coordinates fixes the signs in
Cannas §4.1 before applying them in the real bundle charts. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff

namespace CannasHarness.Smooth.Ch04ActualCotangentProduct

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev CDual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ
abbrev CPhase (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E × CDual E

def dualSplit : CDual (E × F) →L[ℝ] CDual E × CDual F :=
  ((ContinuousLinearMap.compL ℝ E (E×F) ℝ).flip (ContinuousLinearMap.inl ℝ E F)).prod
    ((ContinuousLinearMap.compL ℝ F (E×F) ℝ).flip (ContinuousLinearMap.inr ℝ E F))

def dualJoin : (CDual E × CDual F) →L[ℝ] CDual (E × F) :=
  ((ContinuousLinearMap.compL ℝ (E×F) E ℝ).flip (ContinuousLinearMap.fst ℝ E F)).comp
      (ContinuousLinearMap.fst ℝ (CDual E) (CDual F)) +
    ((ContinuousLinearMap.compL ℝ (E×F) F ℝ).flip (ContinuousLinearMap.snd ℝ E F)).comp
      (ContinuousLinearMap.snd ℝ (CDual E) (CDual F))

@[simp] theorem dualSplit_left (p : CDual (E × F)) (x : E) :
    (dualSplit p).1 x = p (x,0) := rfl

@[simp] theorem dualSplit_right (p : CDual (E × F)) (y : F) :
    (dualSplit p).2 y = p (0,y) := rfl

@[simp] theorem dualJoin_eval (p : CDual E × CDual F) (x : E × F) :
    dualJoin p x = p.1 x.1 + p.2 x.2 := rfl

theorem dual_eval_decompose (p : CDual (E × F)) (x : E × F) :
    p x = (dualSplit p).1 x.1 + (dualSplit p).2 x.2 := by
  rw [dualSplit_left,dualSplit_right,← map_add]
  exact congrArg p (Prod.ext (add_zero _) (zero_add _)).symm

theorem dualJoin_split (p : CDual (E × F)) : dualJoin (dualSplit p) = p := by
  apply ContinuousLinearMap.ext
  exact fun x => (dual_eval_decompose p x).symm

theorem dualSplit_join (p : CDual E × CDual F) : dualSplit (dualJoin p) = p := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext
  · intro x
    simp only [dualSplit_left,dualJoin_eval,map_zero,add_zero]
  · intro y
    simp only [dualSplit_right,dualJoin_eval,map_zero,zero_add]

def splitPhaseCLM : CPhase (E × F) →L[ℝ] CPhase E × CPhase F :=
  let B := ContinuousLinearMap.fst ℝ (E×F) (CDual (E×F))
  let P := dualSplit (E := E) (F := F) ∘L ContinuousLinearMap.snd ℝ (E×F) (CDual (E×F))
  (((ContinuousLinearMap.fst ℝ E F).comp B).prod
    ((ContinuousLinearMap.fst ℝ (CDual E) (CDual F)).comp P)).prod
    (((ContinuousLinearMap.snd ℝ E F).comp B).prod
      ((ContinuousLinearMap.snd ℝ (CDual E) (CDual F)).comp P))

def joinPhaseCLM : (CPhase E × CPhase F) →L[ℝ] CPhase (E × F) :=
  let L := ContinuousLinearMap.fst ℝ (CPhase E) (CPhase F)
  let R := ContinuousLinearMap.snd ℝ (CPhase E) (CPhase F)
  (((ContinuousLinearMap.fst ℝ E (CDual E)).comp L).prod
    ((ContinuousLinearMap.fst ℝ F (CDual F)).comp R)).prod
    (dualJoin (E := E) (F := F) ∘L
      (((ContinuousLinearMap.snd ℝ E (CDual E)).comp L).prod
        ((ContinuousLinearMap.snd ℝ F (CDual F)).comp R)))

theorem splitPhase_eval (w : CPhase (E × F)) :
    splitPhaseCLM w =
      ((w.1.1,(dualSplit w.2).1),(w.1.2,(dualSplit w.2).2)) := rfl

theorem joinPhase_eval (w : CPhase E × CPhase F) :
    joinPhaseCLM w = ((w.1.1,w.2.1),dualJoin (w.1.2,w.2.2)) := rfl

theorem joinPhase_split (w : CPhase (E × F)) : joinPhaseCLM (splitPhaseCLM w) = w := by
  exact Prod.ext rfl (dualJoin_split w.2)

theorem splitPhase_join (w : CPhase E × CPhase F) : splitPhaseCLM (joinPhaseCLM w) = w := by
  rw [joinPhase_eval,splitPhase_eval,dualSplit_join]

def phaseSplit : CPhase (E × F) ≃L[ℝ] (CPhase E × CPhase F) :=
  ContinuousLinearEquiv.equivOfInverse splitPhaseCLM joinPhaseCLM joinPhase_split splitPhase_join

/-- The author uses minus the exterior derivative of p dx. -/
def canonicalPhase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : CPhase E) : ℝ := v.2 u.1 - u.2 v.1

theorem canonicalPhase_split (u v : CPhase (E × F)) :
    canonicalPhase u v =
      canonicalPhase (phaseSplit u).1 (phaseSplit v).1 +
        canonicalPhase (phaseSplit u).2 (phaseSplit v).2 := by
  change v.2 u.1 - u.2 v.1 =
    (dualSplit v.2).1 u.1.1 - (dualSplit u.2).1 v.1.1 +
      ((dualSplit v.2).2 u.1.2 - (dualSplit u.2).2 v.1.2)
  rw [dual_eval_decompose v.2 u.1,dual_eval_decompose u.2 v.1]
  exact (sub_add_sub_comm _ _ _ _).symm

def negateFiberPhase : CPhase E →L[ℝ] CPhase E :=
  (ContinuousLinearMap.fst ℝ E (CDual E)).prod (-ContinuousLinearMap.snd ℝ E (CDual E))

theorem canonicalPhase_negateFiber (u v : CPhase E) :
    canonicalPhase (negateFiberPhase u) (negateFiberPhase v) = -canonicalPhase u v := by
  change -v.2 u.1 - (-u.2 v.1) = -(v.2 u.1 - u.2 v.1)
  rw [sub_neg_eq_add,add_comm,← sub_eq_add_neg,neg_sub]

#print axioms dualJoin_split
#print axioms dualSplit_join
#print axioms phaseSplit
#print axioms canonicalPhase_split
#print axioms canonicalPhase_negateFiber
end CannasHarness.Smooth.Ch04ActualCotangentProduct
