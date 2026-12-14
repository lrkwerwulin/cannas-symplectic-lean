import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/-! Corrected size range in the printed §26.3 example: genuine real
skew-symmetric matrices, with their actual matrix commutator. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Matrix
open Set Matrix
namespace CannasHarness.Smooth.Ch26Orthogonal

variable (n : Type*)

def actualSkewMatrices : Submodule ℝ (Matrix n n ℝ) where
  carrier := {A | Aᵀ = -A}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB
    change Aᵀ = -A at hA
    change Bᵀ = -B at hB
    change (A+B)ᵀ = -(A+B)
    simp [hA,hB,add_comm]
  smul_mem' := by
    intro r A hA
    change Aᵀ = -A at hA
    change (r • A)ᵀ = -(r • A)
    simp [hA]

abbrev ActualSkew (n : Type*) := ↥(actualSkewMatrices n)

theorem actualSkew_mem {A : Matrix n n ℝ} : A ∈ actualSkewMatrices n ↔ Aᵀ = -A := Iff.rfl

variable {n}
variable [Fintype n]

def actualSkewBracket (A B : ActualSkew n) : ActualSkew n :=
  ⟨A.val*B.val - B.val*A.val, by
    change (A.val*B.val-B.val*A.val)ᵀ = -(A.val*B.val-B.val*A.val)
    have hA := (actualSkew_mem n).mp A.property
    have hB := (actualSkew_mem n).mp B.property
    simp [Matrix.transpose_mul, hA, hB, neg_sub]⟩

theorem actualSkewBracket_value (A B : ActualSkew n) :
    (actualSkewBracket A B).val = A.val*B.val-B.val*A.val := rfl

def actualSkewCommutatorSpan : Submodule ℝ (ActualSkew n) :=
  Submodule.span ℝ (range (fun AB : ActualSkew n × ActualSkew n => actualSkewBracket AB.1 AB.2))

variable [DecidableEq n]

omit [Fintype n] in
def skewElementary (i j : n) : ActualSkew n :=
  ⟨Matrix.single i j 1 - Matrix.single j i 1, by
    change (Matrix.single i j (1:ℝ) - Matrix.single j i 1)ᵀ =
      -(Matrix.single i j (1:ℝ) - Matrix.single j i 1)
    simp [Matrix.transpose_single,neg_sub]⟩

omit [Fintype n] in
theorem skewElementary_value (i j : n) :
    (skewElementary i j).val = Matrix.single i j (1:ℝ) - Matrix.single j i 1 := rfl

omit [Fintype n] in
theorem skewElementary_diag (i : n) : skewElementary i i = 0 := by
  apply Subtype.ext
  simp [skewElementary]

/-- For a genuinely distinct intermediate axis, a single matrix
commutator is the exact elementary rotation for the other two axes. -/
theorem actual_skew_elementary_bracket (i j k : n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    actualSkewBracket (skewElementary i k) (skewElementary k j) = skewElementary i j := by
  apply Subtype.ext
  simp [actualSkewBracket_value,skewElementary_value,sub_mul,mul_sub,hij,hik,hjk,
    Ne.symm hij,Ne.symm hik,Ne.symm hjk]

omit [Fintype n] in
private theorem smul_single_one (r : ℝ) (i j : n) :
    r • (Matrix.single i j (1:ℝ)) = Matrix.single i j r := by
  ext a b
  by_cases ha : i = a <;> by_cases hb : j = b <;> simp [Matrix.single,ha,hb,smul_eq_mul]

private theorem split_skew_matrix (A : ActualSkew n) :
    (1/2 : ℝ) • (∑ i : n, ∑ j : n, A.val i j • skewElementary i j) = A := by
  have hs : (∑ i : n, ∑ j : n, A.val i j • Matrix.single i j (1:ℝ)) = A.val := by
    simp_rw [smul_single_one]
    exact (Matrix.matrix_eq_sum_single A.val).symm
  have ht : (∑ i : n, ∑ j : n, A.val i j • Matrix.single j i (1:ℝ)) = A.valᵀ := by
    have h := congrArg Matrix.transpose hs
    simpa only [Matrix.transpose_sum,Matrix.transpose_smul,Matrix.transpose_single] using h
  have hd : (∑ i : n, ∑ j : n, A.val i j • (skewElementary i j).val) = A.val - A.valᵀ := by
    simp_rw [skewElementary_value,smul_sub,Finset.sum_sub_distrib,hs,ht]
  have ha := (actualSkew_mem n).mp A.property
  let incl : ActualSkew n →ₗ[ℝ] Matrix n n ℝ := (actualSkewMatrices n).subtype
  apply Subtype.ext
  have h :
      incl ((1/2 : ℝ) • (∑ i : n, ∑ j : n, A.val i j • skewElementary i j)) =
        (1/2 : ℝ) • (A.val - A.valᵀ) := by
    simp only [map_smul,map_sum]
    exact congrArg ((1/2 : ℝ) • ·) hd
  change ((1/2 : ℝ) • (∑ i : n, ∑ j : n, A.val i j • skewElementary i j)).val = A.val
  rw [show ((1/2 : ℝ) • (∑ i : n, ∑ j : n, A.val i j • skewElementary i j)).val =
    (1/2 : ℝ) • (A.val - A.valᵀ) from h, ha]
  ext i j
  change (1/2 : ℝ) * (A.val i j - -A.val i j) = A.val i j
  ring

/-- All real skew-symmetric matrices are actual linear combinations of
their commutators in size at least three. This is a bracket-generation
statement on the native matrix algebra, not a replacement Lie group. -/
theorem actual_so_brackets_span (hsize : 2 < Fintype.card n) :
    actualSkewCommutatorSpan (n := n) = ⊤ := by
  set S := actualSkewCommutatorSpan (n := n)
  have hin (i j : n) : skewElementary i j ∈ S := by
    by_cases hij : i = j
    · subst j
      rw [skewElementary_diag]
      exact S.zero_mem
    · let s : Finset n := {i,j}
      have hs : s.card = 2 := by simp [s,hij]
      have hlt : s.card < (Finset.univ : Finset n).card := by simpa [hs] using hsize
      obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hik : i ≠ k := fun e => hk (by simp [s,←e])
      have hjk : j ≠ k := fun e => hk (by simp [s,←e])
      rw [←actual_skew_elementary_bracket i j k hij hik hjk]
      exact Submodule.subset_span ⟨(skewElementary i k,skewElementary k j),rfl⟩
  apply top_unique
  intro A _
  rw [←split_skew_matrix A]
  exact S.smul_mem _ (S.sum_mem (fun i _ => S.sum_mem (fun j _ => S.smul_mem _ (hin i j))))

#print axioms actualSkewBracket_value
#print axioms actual_skew_elementary_bracket
#print axioms actual_so_brackets_span
end CannasHarness.Smooth.Ch26Orthogonal
