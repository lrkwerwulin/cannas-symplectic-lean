import CannasHarness.Chapter30ActualPairedAlternatingPolynomial
import Mathlib.Tactic

/-! Exact nonzero normalization of the actual pair
alternation, and determinant one of the standard skew matrix.
Every nonvanishing signed term is positive, rather than
assuming a top coefficient or importing a wide older calculus. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
noncomputable section
open Function Equiv Equiv.Perm
open scoped BigOperators
namespace CannasHarness.Smooth.Ch30BookCircle

def bookPairReferenceEntry {n : ℕ} (p q : PairIndex n) : ℝ :=
  if p.1=q.1 then if p.2=q.2 then 0 else if p.2 then -1 else 1 else 0

def bookPairReferenceMatrix (n : ℕ) : Matrix (PairIndex n) (PairIndex n) ℝ :=
  fun p q => bookPairReferenceEntry p q

private def boolPairFlip (b : Bool) : Equiv.Perm Bool :=
  if b then Equiv.swap false true else 1

@[simp] private theorem boolPairFlip_false_arg (b : Bool) : boolPairFlip b false=b := by
  cases b <;> simp [boolPairFlip]

@[simp] private theorem boolPairFlip_true_arg (b : Bool) : boolPairFlip b true=(!b) := by
  cases b <;> simp [boolPairFlip]

private theorem pair_color_distinct {n : ℕ} (σ : Equiv.Perm (PairIndex n))
    {i : Fin n} (h : (σ (i,false)).1=(σ (i,true)).1) :
    (σ (i,false)).2≠(σ (i,true)).2 := by
  intro j
  exact Bool.false_ne_true (congrArg Prod.snd (σ.injective (Prod.ext h j)))

private theorem bool_eq_not_of_ne {a b : Bool} (h : a≠b) : b=(!a) := by
  cases a <;> cases b <;> simp_all

private theorem paired_block_sign {n : ℕ} (p : Equiv.Perm (Fin n)) :
    sign (prodCongrLeft (fun _ : Bool => p))=1 := by
  rw [sign_prodCongrLeft,Fintype.prod_bool]
  apply Units.ext
  change ((p.sign : ℤ) * (p.sign : ℤ))=1
  exact Int.isUnit_mul_self p.sign.isUnit

/-- Each literal reference summand is 1 for a permutation
of full pairs with independent flips, and is 0 otherwise. -/
theorem book_reference_paired_summand {n : ℕ} (σ : Equiv.Perm (PairIndex n)) :
    ((σ.sign : ℤ) : ℝ) *
        ∏ i, bookPairReferenceEntry (σ (i,false)) (σ (i,true)) =
      if (∀ i : Fin n, (σ (i,false)).1=(σ (i,true)).1) then 1 else 0 := by
  classical
  by_cases hp : ∀ i : Fin n, (σ (i,false)).1=(σ (i,true)).1
  · rw [if_pos hp]
    let p : Fin n→Fin n := fun i => (σ (i,false)).1
    have hc (i : Fin n) := pair_color_distinct σ (hp i)
    have hpInj : Injective p := by
      intro i j h
      have h' : (σ (i,false)).1=(σ (j,false)).1 := h
      by_cases heq : (σ (i,false)).2=(σ (j,false)).2
      · exact congrArg Prod.fst (σ.injective (Prod.ext h' heq))
      · have hcolor : (σ (i,true)).2=(σ (j,false)).2 :=
          (bool_eq_not_of_ne (hc i)).trans (bool_eq_not_of_ne heq).symm
        have hPos := σ.injective (Prod.ext ((hp i).symm.trans h') hcolor)
        exact (Bool.false_ne_true (congrArg Prod.snd hPos).symm).elim
    let q : Equiv.Perm (Fin n) := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hpInj)
    let ε (i : Fin n) : Equiv.Perm Bool := boolPairFlip (σ (i,false)).2
    have hf : σ=prodCongrLeft (fun _ : Bool => q)*prodCongrRight ε := by
      apply Equiv.ext
      intro a
      obtain ⟨i,b⟩ := a
      cases b
      · change σ (i,false)=(q i, ε i false)
        rw [show ε i false=(σ (i,false)).2 from boolPairFlip_false_arg _]
        rfl
      · change σ (i,true)=(q i, ε i true)
        rw [show ε i true=(!(σ (i,false)).2) from boolPairFlip_true_arg _]
        exact Prod.ext (hp i).symm (bool_eq_not_of_ne (hc i))
    have hs : sign σ=∏ i, sign (ε i) := by
      rw [hf,Equiv.Perm.sign_mul,paired_block_sign,one_mul,sign_prodCongrRight]
    have hFactor (i : Fin n) :
        bookPairReferenceEntry (σ (i,false)) (σ (i,true)) =
          ((sign (ε i) : ℤ) : ℝ) := by
      rw [bookPairReferenceEntry,if_pos (hp i),if_neg (hc i)]
      cases h : (σ (i,false)).2 <;>
        simp [ε,boolPairFlip,h,sign_swap Bool.false_ne_true]
    simp_rw [hFactor,←Int.cast_prod,←Units.coe_prod,←hs]
    exact_mod_cast Int.isUnit_mul_self σ.sign.isUnit
  · rw [if_neg hp]
    obtain ⟨i,hi⟩ := not_forall.mp hp
    have hzero : bookPairReferenceEntry (σ (i,false)) (σ (i,true))=0 := by
      simp [bookPairReferenceEntry,hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]

/-- Calibration by the actual standard pair tensor. -/
def bookPairReferenceConstant (n : ℕ) : ℝ :=
  ∑ σ : Equiv.Perm (PairIndex n), ((σ.sign : ℤ) : ℝ) *
    ∏ i, bookPairReferenceEntry (σ (i,false)) (σ (i,true))

theorem book_pair_reference_constant_pos (n : ℕ) : 0<bookPairReferenceConstant n := by
  classical
  unfold bookPairReferenceConstant
  simp_rw [book_reference_paired_summand]
  have h : (1:ℝ) ≤ ∑ σ : Equiv.Perm (PairIndex n),
      if (∀ i : Fin n, (σ (i,false)).1=(σ (i,true)).1) then 1 else 0 := by
    have h' := Finset.single_le_sum (f:=fun σ : Equiv.Perm (PairIndex n) =>
      if (∀ i : Fin n, (σ (i,false)).1=(σ (i,true)).1) then (1:ℝ) else 0)
        (fun σ (_ : σ∈Finset.univ) => by split <;> norm_num) (Finset.mem_univ 1)
    simpa only [Perm.one_apply, implies_true, if_true] using h'
  exact (show (0:ℝ)<1 by norm_num).trans_le h

theorem book_pair_reference_matrix_det (n : ℕ) : (bookPairReferenceMatrix n).det=1 := by
  classical
  let B : Matrix Bool Bool ℝ := fun a b => if a=b then 0 else if a then -1 else 1
  have hB : B.det=1 := by
    rw [←Matrix.det_reindex_self finTwoEquiv.symm B,Matrix.det_fin_two]
    norm_num [B,Matrix.reindex_apply,finTwoEquiv]
  let e : Bool×Fin n ≃ PairIndex n := Equiv.prodComm Bool (Fin n)
  have h : Matrix.reindex e e (Matrix.blockDiagonal (fun _ : Fin n => B))=bookPairReferenceMatrix n := by
    ext p q
    rcases p with ⟨a,b⟩
    rcases q with ⟨c,d⟩
    simp [B,e,bookPairReferenceMatrix,bookPairReferenceEntry,Matrix.reindex_apply,Matrix.blockDiagonal_apply]
  rw [←h,Matrix.det_reindex_self,Matrix.det_blockDiagonal]
  simp [hB]

#print axioms book_reference_paired_summand
#print axioms book_pair_reference_constant_pos
#print axioms book_pair_reference_matrix_det
end CannasHarness.Smooth.Ch30BookCircle
