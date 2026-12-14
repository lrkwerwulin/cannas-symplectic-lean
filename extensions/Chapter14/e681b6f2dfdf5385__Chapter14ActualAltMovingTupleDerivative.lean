import CannasHarness.Chapter14ActualComplexAltDerivativeSlot
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Derivative of a moving real-lifted tuple in the literal complex fibre

Both the coefficient table and the real arguments may vary. The genuine
finite multilinear evaluation formula and the real Fréchet product rule
give the fixed-tuple term plus the sum of terms with one replaced slot.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1240000
noncomputable section

open Module
open scoped TensorProduct ContDiff BigOperators
namespace CannasHarness.Chapter14ActualComplexification

section Evaluation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Type*} [Fintype κ] {k : ℕ}

theorem cx_actual_alt_eval_real_lift_via_word (b : Basis κ ℝ E)
    (w : ActualAlt (Fin k) (Cx E)) (v : Fin k → E) :
    w (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i) =
      ∑ t : Fin k → κ, cxActualAltCoeff (b.baseChange ℂ) w t *
        ∏ i, (b.coord (t i) (v i) : ℂ) := by
  let B := b.baseChange ℂ
  let q : Fin k → Cx E := fun i => (1 : ℂ) ⊗ₜ[ℝ] v i
  have h := DFunLike.congr_fun (cx_multilinear_coordinates B w.toMultilinearMap) q
  simp only [MultilinearMap.sum_apply, MultilinearMap.smul_apply, cx_covector_product_apply,
    smul_eq_mul] at h
  have he (j : κ) (i : Fin k) : B.coord j (q i) = (b.coord j (v i) : ℂ) := by
    dsimp only [B,q]
    rw [Basis.coord_apply, Basis.baseChange_repr_tmul, Basis.coord_apply]
    simp [Algebra.smul_def]
  have h' : w q = ∑ t : Fin k → κ, cxActualAltCoeff B w t *
      ∏ i, B.coord (t i) (q i) := h
  change w q = ∑ t : Fin k → κ, cxActualAltCoeff B w t * ∏ i, (b.coord (t i) (v i) : ℂ)
  simpa only [he] using h'

omit [Fintype κ] in
theorem cx_actual_real_word_product_replace (b : Basis κ ℝ E)
    (v : Fin k → E) (t : Fin k → κ) (i : Fin k) (z : E) :
    (∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, (b.coord (t j) (v j) : ℂ)) *
      (b.coord (t i) z : ℂ) =
      ∏ j, (b.coord (t j) (Function.update v i z j) : ℂ) := by
  let f (j : Fin k) := (b.coord (t j) (v j) : ℂ)
  let g (j : Fin k) := (b.coord (t j) (Function.update v i z j) : ℂ)
  have he : (∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, f j) =
      ∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, g j := by
    apply Finset.prod_congr rfl
    intro j hj
    change (b.coord (t j) (v j) : ℂ) = (b.coord (t j) (Function.update v i z j) : ℂ)
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hi : g i = (b.coord (t i) z : ℂ) := by simp [g]
  change (∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, f j) * (b.coord (t i) z : ℂ) =
    ∏ j, g j
  rw [he, ← hi]
  exact Finset.prod_erase_mul Finset.univ g (Finset.mem_univ i)

end Evaluation

section Derivative
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {κ : Type*} [Fintype κ] {k : ℕ}

theorem cx_actual_alt_moving_real_tuple_fderiv (b : Basis κ ℝ E)
    (w : X → ActualAlt (Fin k) (Cx E)) (v : X → Fin k → E)
    (Dv : Fin k → X →L[ℝ] E) (x h : X)
    (hw : DifferentiableAt ℝ (fun y => cxActualAltCoeff (b.baseChange ℂ) (w y)) x)
    (hv : ∀ i, HasFDerivAt (fun y => v y i) (Dv i) x) :
    (fderiv ℝ (fun y => w y (fun i => (1 : ℂ) ⊗ₜ[ℝ] v y i)) x) h =
      (fderiv ℝ (fun y => w y (fun i => (1 : ℂ) ⊗ₜ[ℝ] v x i)) x) h +
      ∑ i : Fin k, w x (fun j => (1 : ℂ) ⊗ₜ[ℝ] Function.update (v x) i (Dv i h) j) := by
  let F (y : X) := cxActualAltCoeff (b.baseChange ℂ) (w y)
  let D := fderiv ℝ F x
  let Q (t : Fin k → κ) : ((Fin k → κ) → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj t
  let DF (t : Fin k → κ) : X →L[ℝ] ℂ := (Q t).comp D
  let L (j : κ) : E →L[ℝ] ℂ := Complex.ofRealCLM.comp (b.coord j).toContinuousLinearMap
  let A (t : Fin k → κ) (i : Fin k) (y : X) := L (t i) (v y i)
  let DA (t : Fin k → κ) (i : Fin k) := (L (t i)).comp (Dv i)
  let P (t : Fin k → κ) (y : X) := ∏ i, A t i y
  let DP (t : Fin k → κ) : X →L[ℝ] ℂ :=
    ∑ i : Fin k, (∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, A t j x) • DA t i
  let T : X →L[ℝ] ℂ := ∑ t : Fin k → κ, (F x t • DP t + P t x • DF t)
  let S : X →L[ℝ] ℂ := ∑ t : Fin k → κ, P t x • DF t
  have hF (t : Fin k → κ) : HasFDerivAt (fun y => F y t) (DF t) x :=
    (Q t).hasFDerivAt.comp x hw.hasFDerivAt
  have hA (t : Fin k → κ) (i : Fin k) : HasFDerivAt (A t i) (DA t i) x :=
    (L (t i)).hasFDerivAt.comp x (hv i)
  have hP (t : Fin k → κ) : HasFDerivAt (P t) (DP t) x :=
    HasFDerivAt.finsetProd (u := Finset.univ) (fun i _ => hA t i)
  have hT : HasFDerivAt (fun y => ∑ t : Fin k → κ, F y t * P t y) T x :=
    HasFDerivAt.fun_sum (u := Finset.univ) (fun t _ => (hF t).mul (hP t))
  have hS : HasFDerivAt (fun y => ∑ t : Fin k → κ, F y t * P t x) S x :=
    HasFDerivAt.fun_sum (u := Finset.univ) (fun t _ => (hF t).mul_const (P t x))
  have eT : (fun y => ∑ t : Fin k → κ, F y t * P t y) =
      fun y => w y (fun i => (1 : ℂ) ⊗ₜ[ℝ] v y i) :=
    funext (fun y => (cx_actual_alt_eval_real_lift_via_word b (w y) (v y)).symm)
  have eS : (fun y => ∑ t : Fin k → κ, F y t * P t x) =
      fun y => w y (fun i => (1 : ℂ) ⊗ₜ[ℝ] v x i) :=
    funext (fun y => (cx_actual_alt_eval_real_lift_via_word b (w y) (v x)).symm)
  rw [eT] at hT
  rw [eS] at hS
  have hR : (∑ t : Fin k → κ, F x t *
      ∑ i : Fin k, (∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, A t j x) * DA t i h) =
      ∑ i : Fin k, w x (fun j => (1 : ℂ) ⊗ₜ[ℝ] Function.update (v x) i (Dv i h) j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [cx_actual_alt_eval_real_lift_via_word b (w x)]
    apply Finset.sum_congr rfl
    intro t _
    congr 1
    exact cx_actual_real_word_product_replace b (v x) t i (Dv i h)
  rw [hT.fderiv, hS.fderiv]
  simp only [T,S,DP,add_apply,sum_apply,smul_apply,smul_eq_mul,Finset.sum_add_distrib,hR]
  exact add_comm _ _

end Derivative

#print axioms cx_actual_alt_eval_real_lift_via_word
#print axioms cx_actual_real_word_product_replace
#print axioms cx_actual_alt_moving_real_tuple_fderiv

end CannasHarness.Chapter14ActualComplexification
