import CannasHarness.Chapter26ActualCompactSymplecticMatrixUnits
import Mathlib.LinearAlgebra.Span.Basic

/-! The original quaternionic skew-adjoint matrices are spanned by their
actual commutators. A genuine diagonal pure quaternion can generate the
off-diagonal directions by left multiplication, with checked quaternion order. -/

open Matrix Set
open scoped Matrix Quaternion BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CannasHarness.Smooth.Ch26CompactSymplectic

variable {n : Type*} [DecidableEq n]
local notation "Mat" => Matrix n n ℍ[ℝ]

private theorem sp_diag_three_coordinates (i : n) (q : ℍ[ℝ]) (h : star q = -q) :
    spDiagonal i q h = q.imI • spI i + q.imJ • spJ i + q.imK • spK i := by
  have e : q = q.imI • qi + q.imJ • qj + q.imK • qk := by
    apply Quaternion.ext <;> simp [qi,qj,qk,Quaternion.star_eq_neg.mp h]
  let L : ℍ[ℝ] →ₗ[ℝ] Mat := Matrix.singleLinearMap ℝ i i
  apply Subtype.ext
  simpa only [L, map_add, map_smul, Matrix.singleLinearMap_apply, Submodule.coe_smul,
    Submodule.coe_add, spDiagonal_val] using congrArg L e

variable [Fintype n]

/-- Half the sum of the genuine paired quaternionic matrix units is the
actual skew-adjoint matrix, including its diagonal. -/
theorem sp_matrix_decomposition (A : ActualSp n) :
    (1/2 : ℝ) • (∑ i : n, ∑ j : n, spPairedUnit i j (A.1 i j)) = A := by
  let incl : ActualSp n →ₗ[ℝ] Mat := (spSubmodule n).subtype
  apply Subtype.ext
  change incl ((1/2 : ℝ) • (∑ i : n, ∑ j : n, spPairedUnit i j (A.1 i j))) = A.1
  simp only [map_smul, map_sum, incl, Submodule.subtype_apply, spPairedUnit_val]
  simp_rw [Finset.sum_sub_distrib]
  have h : (∑ i : n, ∑ j : n, single i j (A.1 i j)) = A.1 := (Matrix.matrix_eq_sum_single _).symm
  have ht : (∑ i : n, ∑ j : n, single j i (star (A.1 i j))) = (A.1 : Mat)ᴴ := by
    simpa only [Matrix.conjTranspose_sum (α := ℍ[ℝ]), Matrix.conjTranspose_single (α := ℍ[ℝ])] using
      congrArg Matrix.conjTranspose h
  rw [h, ht, sp_conjTranspose A, sub_neg_eq_add, ← two_smul ℝ]
  rw [smul_smul, show (1/2 : ℝ) * 2 = 1 by norm_num, one_smul]

def spBracketSpan (n : Type*) [Fintype n] : Submodule ℝ (ActualSp n) :=
  Submodule.span ℝ (Set.range (fun p : ActualSp n × ActualSp n => ⁅p.1,p.2⁆))

omit [DecidableEq n] in
theorem sp_bracket_mem_span (A B : ActualSp n) : ⁅A,B⁆ ∈ spBracketSpan n :=
  Submodule.subset_span ⟨(A,B),rfl⟩

omit [DecidableEq n] in
private theorem sp_of_two_smul_mem {A : ActualSp n} (h : (2 : ℝ) • A ∈ spBracketSpan n) :
    A ∈ spBracketSpan n := by
  have e := (spBracketSpan n).smul_mem (1/2 : ℝ) h
  rwa [smul_smul, show (1/2 : ℝ) * 2 = 1 by norm_num, one_smul] at e

theorem sp_diagonal_mem_span (i : n) (q : ℍ[ℝ]) (h : star q = -q) :
    spDiagonal i q h ∈ spBracketSpan n := by
  let S := spBracketSpan n
  have hI : spI i ∈ S := by
    apply sp_of_two_smul_mem
    rw [← sp_bracket_JK]
    exact sp_bracket_mem_span _ _
  have hJ : spJ i ∈ S := by
    apply sp_of_two_smul_mem
    rw [← sp_bracket_KI]
    exact sp_bracket_mem_span _ _
  have hK : spK i ∈ S := by
    apply sp_of_two_smul_mem
    rw [← sp_bracket_IJ]
    exact sp_bracket_mem_span _ _
  rw [sp_diag_three_coordinates]
  exact S.add_mem (S.add_mem (S.smul_mem _ hI) (S.smul_mem _ hJ)) (S.smul_mem _ hK)

theorem sp_paired_mem_span (i j : n) (q : ℍ[ℝ]) : spPairedUnit i j q ∈ spBracketSpan n := by
  by_cases h : i = j
  · subst j
    have pure : star (q - star q) = -(q - star q) := by rw [star_sub q (star q), star_star q, neg_sub]
    have e : spPairedUnit i i q = spDiagonal i (q - star q) pure := by
      apply Subtype.ext
      exact (map_sub (Matrix.singleLinearMap ℝ i i) ..).symm
    rw [e]
    exact sp_diagonal_mem_span _ _ _
  · have e := sp_bracket_mem_span (spI i) (spPairedUnit i j (-(qi*q)))
    have ei : qi * (-(qi*q)) = q := by
      rw [mul_neg qi (qi*q), ← mul_assoc, qi_square, neg_mul (1 : ℍ[ℝ]) q, one_mul, neg_neg]
    rw [sp_bracket_diag_paired i j h qi (-(qi*q)) qi_star, ei] at e
    exact e

theorem sp_perfect : spBracketSpan n = ⊤ := by
  apply top_unique
  intro A _
  rw [← sp_matrix_decomposition A]
  exact (spBracketSpan n).smul_mem _ ((spBracketSpan n).sum_mem fun i _ =>
    (spBracketSpan n).sum_mem fun j _ => sp_paired_mem_span i j (A.1 i j))

end CannasHarness.Smooth.Ch26CompactSymplectic

#print axioms CannasHarness.Smooth.Ch26CompactSymplectic.sp_matrix_decomposition
#print axioms CannasHarness.Smooth.Ch26CompactSymplectic.sp_perfect
