import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Tactic.Abel

/-! Cannas §18.3, insertion and Lie derivative in an actual open model.
The zero-time pullback comparison is proved in the following module. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section
open ContinuousLinearMap ContinuousAlternatingMap
open scoped Topology

namespace CannasHarness.Ch18ActualLieInsertion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev AlternatingForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  E [⋀^Fin n]→L[ℝ] ℝ

def insertField {n : ℕ} (Y : E → E) (A : E → AlternatingForm E (n+1)) (x : E) :
    AlternatingForm E n :=
  (A x).curryLeft (Y x)

def lieJet {n : ℕ} (X : E → E) (A : E → AlternatingForm E n) (x : E) :
    AlternatingForm E n :=
  fderiv ℝ A x (X x) +
    (A x).fderivCompContinuousLinearMap (.id ℝ E) (fderiv ℝ X x)

set_option backward.isDefEq.respectTransparency false in
theorem hasFDerivAt_insertField {n : ℕ} {A : E → AlternatingForm E (n+1)} {Y : E → E} {x : E}
    (hA : DifferentiableAt ℝ A x) (hY : DifferentiableAt ℝ Y x) :
    HasFDerivAt (insertField Y A)
      ((ContinuousLinearMap.apply ℝ (AlternatingForm E n) (Y x)).comp
        ((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := n)).toContinuousLinearMap.comp
          (fderiv ℝ A x)) +
        (A x).curryLeft.comp (fderiv ℝ Y x)) x := by
  let C : AlternatingForm E (n+1) →L[ℝ] (E →L[ℝ] AlternatingForm E n) :=
    ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap
  have hc0 := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
    (E := AlternatingForm E (n+1)) (F := E →L[ℝ] AlternatingForm E n) C (x := A x)
  have hc : HasFDerivAt (C ∘ A) (C.comp (fderiv ℝ A x)) x :=
    HasFDerivAt.comp (f := A) (g := ⇑C) x hc0 hA.hasFDerivAt
  refine (hc.clm_apply hY.hasFDerivAt).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro u
  exact add_comm _ _

theorem fderiv_insertField {n : ℕ} {A : E → AlternatingForm E (n+1)} {Y : E → E} {x : E}
    (hA : DifferentiableAt ℝ A x) (hY : DifferentiableAt ℝ Y x) (u : E) :
    fderiv ℝ (insertField Y A) x u =
      (fderiv ℝ A x u).curryLeft (Y x) + (A x).curryLeft (fderiv ℝ Y x u) := by
  rw [(hasFDerivAt_insertField hA hY).fderiv]
  rfl

@[simp] theorem pullbackSlotDerivative_apply {n : ℕ} (a : AlternatingForm E n)
    (B : E →L[ℝ] E) (v : Fin n → E) :
    a.fderivCompContinuousLinearMap (.id ℝ E) B v =
      ∑ i, a (Function.update v i (B (v i))) := by
  rw [ContinuousAlternatingMap.fderivCompContinuousLinearMap_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update_of_ne h]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem update_head {n : ℕ} (y z : E) (v : Fin n → E) :
    Function.update (Matrix.vecCons y v) 0 z = Matrix.vecCons z v := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem update_tail {n : ℕ} (y z : E) (v : Fin n → E) (i : Fin n) :
    Function.update (Matrix.vecCons y v) i.succ z =
      Matrix.vecCons y (Function.update v i z) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
  · by_cases h : k = i
    · subst k
      simp
    · have hh : k.succ ≠ i.succ := fun hk => h (Fin.succ_injective _ hk)
      simp [Function.update_of_ne h, Function.update_of_ne hh]

theorem pullbackSlotDerivative_curryLeft {n : ℕ} (a : AlternatingForm E (n+1))
    (B : E →L[ℝ] E) (y : E) :
    (a.fderivCompContinuousLinearMap (.id ℝ E) B).curryLeft y =
      a.curryLeft (B y) + (a.curryLeft y).fderivCompContinuousLinearMap (.id ℝ E) B := by
  ext v
  simp only [ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.add_apply,
    pullbackSlotDerivative_apply]
  rw [Fin.sum_univ_succ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, update_head, update_tail]

/-- Formula from the book with the genuine stock sign
`[X,Y](x) = D Y(x)(X(x)) - D X(x)(Y(x))`.
No closed-form, symplectic-form, or Lie invariance assumption. -/
theorem lieJet_insertion_commutator {n : ℕ} (X Y : E → E)
    (A : E → AlternatingForm E (n+1)) (x : E)
    (hA : DifferentiableAt ℝ A x) (hY : DifferentiableAt ℝ Y x) :
    lieJet X (insertField Y A) x - (lieJet X A x).curryLeft (Y x) =
      (A x).curryLeft (VectorField.lieBracket ℝ X Y x) := by
  unfold lieJet
  rw [fderiv_insertField hA hY]
  unfold insertField
  rw [curryLeft_add, _root_.add_apply, pullbackSlotDerivative_curryLeft]
  rw [VectorField.lieBracket, map_sub]
  abel

#print axioms hasFDerivAt_insertField
#print axioms pullbackSlotDerivative_curryLeft
#print axioms lieJet_insertion_commutator

end CannasHarness.Ch18ActualLieInsertion
