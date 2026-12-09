import CannasHarness.CodexAIGCChapter30NativeHigherWeightDecomposable

/-! Expand the actual repeated curvature wedge into ordered block
words; normalization makes each chosen block exactly two covectors. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section
open scoped BigOperators
open Set Filter Module
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal

namespace CannasHarness.Smooth.NativeHigherWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def wedgeTwoLeft {k : ℕ} (B : NativeAlt E k) : NativeAlt E 2 →ₗ[ℝ] NativeAlt E (k+2) where
  toFun A := wedgeTwo A B
  map_add' A A' := by
    ext v
    simp only [wedgeTwo_apply,ContinuousAlternatingMap.add_apply,add_mul,Finset.sum_add_distrib,
      mul_add]
  map_smul' r A := by
    ext v
    simp only [wedgeTwo_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_assoc, mul_left_comm _ r _]
    simp_rw [← Finset.mul_sum]
    simp_rw [mul_left_comm _ r _, ← Finset.mul_sum]
    ring

def wedgeTwoRight {k : ℕ} (A : NativeAlt E 2) : NativeAlt E k →ₗ[ℝ] NativeAlt E (k+2) where
  toFun B := wedgeTwo A B
  map_add' B B' := by
    ext v
    simp only [wedgeTwo_apply,ContinuousAlternatingMap.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' r B := by
    ext v
    simp only [wedgeTwo_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp only [mul_left_comm _ r _,← Finset.mul_sum]

variable {n : ℕ}

def wordCovectors : (k : ℕ) → (Fin k → Fin n) → Fin (2*k) → Model n →L[ℝ] ℝ
  | 0, _ => Fin.elim0
  | k+1, f => Fin.cons (coord (f 0) 0)
      (Fin.cons (coord (f 0) 1) (wordCovectors k (fun i => f i.succ)))

def pairIndex (k : ℕ) : Fin k × Fin 2 ≃ Fin (2*k) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm k 2))

theorem pairIndex_val (k : ℕ) (i : Fin k) (j : Fin 2) :
    (pairIndex k (i,j)).val = i.val*2+j.val := by
  change j.val + 2*i.val = i.val*2+j.val
  omega

theorem wordCovectors_pair (k : ℕ) (f : Fin k → Fin n) (i : Fin k) (j : Fin 2) :
    wordCovectors k f (pairIndex k (i,j)) = coord (f i) j := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · have hj : j = 0 ∨ j = 1 := by omega
      rcases hj with rfl | rfl
      · have h : pairIndex (k+1) ((0:Fin (k+1)),(0:Fin 2)) = 0 := by
          apply Fin.ext
          rfl
        rw [h]
        rfl
      · have h : pairIndex (k+1) ((0:Fin (k+1)),(1:Fin 2)) = (0 : Fin (2*k+1)).succ := by
          apply Fin.ext
          rfl
        rw [h]
        rfl
    · have h : pairIndex (k+1) (i.succ,j) = (pairIndex k (i,j)).succ.succ := by
        apply Fin.ext
        simp only [pairIndex_val,Fin.val_succ]
        omega
      rw [h,wordCovectors,Fin.cons_succ,Fin.cons_succ]
      exact ih _ i

def wordCoeff (w : Fin n → ℤ) (k : ℕ) (f : Fin k → Fin n) : ℝ :=
  ∏ j, 2/(w (f j) : ℝ)

def wordTensor (k : ℕ) (f : Fin k → Fin n) : NativeAlt (Model n) (2*k) :=
  covectorVolume (2*k) (wordCovectors k f)

/-- The exact ordered word expansion in the actual native wedge. -/
theorem sigma_curvature_formPower_words (w : Fin n → ℤ) (z : Model n) (k : ℕ) :
    (show NativeAlt (Model n) (2*k) from formPower (sigma w).exteriorDerivative k z) =
      ∑ f : Fin k → Fin n, wordCoeff w k f • wordTensor k f := by
  classical
  induction k with
  | zero =>
    have H : Unique (Fin 0 → Fin n) := ⟨⟨Fin.elim0⟩,fun f => funext fun j => Fin.elim0 j⟩
    letI := H
    simp only [Fintype.sum_unique,wordCoeff,Finset.univ_eq_empty,Finset.prod_empty,one_smul]
    rfl
  | succ k ih =>
    let F (i : Fin n) := (2/(w i : ℝ)) • blockArea i
    let G (f : Fin k → Fin n) := wordCoeff w k f • wordTensor k f
    let h (f : Fin (k+1) → Fin n) := wordCoeff w (k+1) f • wordTensor (k+1) f
    let A : NativeAlt (Model n) 2 := (sigma w).exteriorDerivative z
    let B : NativeAlt (Model n) (2*k) := formPower (sigma w).exteriorDerivative k z
    have hA : A = ∑ i, F i := sigma_curvature_weight_sum w z
    have hB : B = ∑ f, G f := ih
    change wedgeTwo A B = ∑ f, h f
    rw [hA,hB]
    change wedgeTwoLeft (∑ f, G f) (∑ i, F i) = ∑ f, h f
    rw [_root_.map_sum]
    let e := Fin.consEquiv (fun _ : Fin (k+1) => Fin n)
    have H : (∑ u : Fin n × (Fin k → Fin n), h (Fin.cons u.1 u.2)) = ∑ f, h f :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [← H,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    change wedgeTwoRight (F i) (∑ f, G f) = _
    rw [_root_.map_sum]
    apply Finset.sum_congr rfl
    intro f _
    have hf : wedgeTwoRight (F i) (G f) = wordCoeff w k f • (wedgeTwoLeft (wordTensor k f) (F i)) := by
      change wedgeTwoRight (F i) (wordCoeff w k f • wordTensor k f) = _
      rw [map_smul]
      rfl
    rw [hf]
    change wordCoeff w k f • (wedgeTwoLeft (wordTensor k f) ((2/(w i : ℝ)) • blockArea i)) =
      h (Fin.cons i f)
    rw [map_smul,smul_smul]
    have he : wedgeTwoLeft (wordTensor k f) (blockArea i) = wordTensor (k+1) (Fin.cons i f) := by
      exact wedgeTwo_covectorVolume_cons (coord i 0) (coord i 1) (wordCovectors k f)
    rw [he]
    unfold h wordCoeff
    rw [Fin.prod_univ_succ,Fin.cons_zero]
    simp only [Fin.cons_succ,mul_comm]

end CannasHarness.Smooth.NativeHigherWeight
