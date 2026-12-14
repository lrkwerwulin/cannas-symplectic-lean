import CannasHarness.Chapter26ActualSpecialUnitaryMatrixUnits
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith

/-! The true elementary decomposition of every skew-Hermitian traceless
matrix, including its imaginary diagonal, and hence its perfect commutator span. -/

open Matrix Complex Set
open scoped Matrix BigOperators

namespace CannasHarness.Smooth.Ch26SpecialUnitary

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

omit [DecidableEq n] in
private theorem su_re_rev (A : ActualSU n) (i j : n) :
    (A.1 j i).re = -(A.1 i j).re := by
  have h := congrArg (fun X : Mat => (X i j).re) (su_conjTranspose A)
  simpa [Matrix.conjTranspose_apply, Complex.star_def] using h

omit [DecidableEq n] in
private theorem su_im_rev (A : ActualSU n) (i j : n) :
    (A.1 j i).im = (A.1 i j).im := by
  have h := congrArg (fun X : Mat => (X i j).im) (su_conjTranspose A)
  simpa [Matrix.conjTranspose_apply, Complex.star_def] using h

omit [DecidableEq n] in
private theorem su_diag_re_zero (A : ActualSU n) (i : n) : (A.1 i i).re = 0 := by
  have h := su_re_rev A i i
  linarith

omit [DecidableEq n] in
private theorem su_diag_im_sum_zero (A : ActualSU n) : ∑ i : n, (A.1 i i).im = 0 := by
  have h := congrArg Complex.im (su_trace A)
  simpa [Matrix.trace] using h

private def realEntries (A : ActualSU n) : Mat := Matrix.of fun i j => ((A.1 i j).re : ℂ)

private def imaginaryOff (A : ActualSU n) : Mat :=
  Matrix.of fun i j => if i = j then 0 else (A.1 i j).im • Complex.I

private theorem smul_one_complex (r : ℝ) : r • (1 : ℂ) = (r : ℂ) := by
  apply Complex.ext <;> simp

private theorem sumF_val (A : ActualSU n) :
    (∑ i : n, ∑ j : n, (A.1 i j).re • unitF i j).1 =
      realEntries A - (realEntries A)ᵀ := by
  let incl : ActualSU n →ₗ[ℝ] Mat := (suSubmodule n).subtype
  change incl (∑ i : n, ∑ j : n, (A.1 i j).re • unitF i j) = _
  simp only [map_sum, map_smul, incl, Submodule.subtype_apply, unitF_val]
  simp_rw [smul_sub, Matrix.smul_single, smul_one_complex, Finset.sum_sub_distrib]
  have h : (∑ i : n, ∑ j : n, single i j ((A.1 i j).re : ℂ)) = realEntries A :=
    Matrix.sum_sum_single _
  have ht : (∑ i : n, ∑ j : n, single j i ((A.1 i j).re : ℂ)) = (realEntries A)ᵀ := by
    simpa only [Matrix.transpose_sum, Matrix.transpose_single] using congrArg Matrix.transpose h
  rw [h, ht]

private theorem sumG_val (A : ActualSU n) :
    (∑ i : n, ∑ j : n, (A.1 i j).im • unitG i j).1 =
      imaginaryOff A + (imaginaryOff A)ᵀ := by
  let incl : ActualSU n →ₗ[ℝ] Mat := (suSubmodule n).subtype
  change incl (∑ i : n, ∑ j : n, (A.1 i j).im • unitG i j) = _
  simp only [map_sum, map_smul, incl, Submodule.subtype_apply, unitG_val]
  have term (i j : n) :
      (A.1 i j).im • (if i = j then 0 else single i j Complex.I + single j i Complex.I) =
        single i j (imaginaryOff A i j) + single j i (imaginaryOff A i j) := by
    by_cases h : i = j
    · simp [imaginaryOff, h]
    · simp [imaginaryOff, h, smul_add, Matrix.smul_single]
  simp_rw [term, Finset.sum_add_distrib]
  have h : (∑ i : n, ∑ j : n, single i j (imaginaryOff A i j)) = imaginaryOff A :=
    (Matrix.matrix_eq_sum_single _).symm
  have ht : (∑ i : n, ∑ j : n, single j i (imaginaryOff A i j)) = (imaginaryOff A)ᵀ := by
    simpa only [Matrix.transpose_sum, Matrix.transpose_single] using congrArg Matrix.transpose h
  rw [h, ht]

private theorem sumH_val (A : ActualSU n) (p : n) :
    (∑ i : n, (A.1 i i).im • unitH i p).1 =
      Matrix.diagonal (fun i => (A.1 i i).im • Complex.I) := by
  let incl : ActualSU n →ₗ[ℝ] Mat := (suSubmodule n).subtype
  change incl (∑ i : n, (A.1 i i).im • unitH i p) = _
  simp only [map_sum, map_smul, incl, Submodule.subtype_apply, unitH_val,
    smul_sub, Matrix.smul_single, Finset.sum_sub_distrib]
  have hz : (∑ i : n, (A.1 i i).im • Complex.I) = 0 := by
    rw [← Finset.sum_smul, su_diag_im_sum_zero, zero_smul]
  have hp : (∑ i : n, single p p ((A.1 i i).im • Complex.I)) = 0 := by
    let L : ℂ →ₗ[ℝ] Mat := Matrix.singleLinearMap ℝ p p
    change ∑ i : n, L ((A.1 i i).im • Complex.I) = 0
    rw [← map_sum, hz, map_zero]
  rw [Matrix.sum_single_eq_diagonal, hp, sub_zero]

/-- Every original traceless skew-Hermitian matrix is a real linear combination
of three actual plane generators; the trace condition handles the diagonal. -/
theorem su_elementary_decomposition (A : ActualSU n) (p : n) :
    (1 / 2 : ℝ) •
      ((∑ i : n, ∑ j : n, (A.1 i j).re • unitF i j) +
       (∑ i : n, ∑ j : n, (A.1 i j).im • unitG i j)) +
      (∑ i : n, (A.1 i i).im • unitH i p) = A := by
  apply Subtype.ext
  simp only [Submodule.coe_add, Submodule.coe_smul, sumF_val, sumG_val, sumH_val]
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    apply Complex.ext <;>
      simp [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply,
        realEntries, imaginaryOff,
        su_diag_re_zero]
  · have hr := su_re_rev A i j
    have hi := su_im_rev A i j
    apply Complex.ext <;>
      simp [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply,
        realEntries, imaginaryOff,
        h, Ne.symm h, hr, hi] <;> ring

/-- The real linear span of the actual native commutators. -/
def suBracketSpan (n : Type*) [Fintype n] : Submodule ℝ (ActualSU n) :=
  Submodule.span ℝ (Set.range (fun p : ActualSU n × ActualSU n => ⁅p.1,p.2⁆))

omit [DecidableEq n] in
theorem su_bracket_mem_span (A B : ActualSU n) : ⁅A,B⁆ ∈ suBracketSpan n :=
  Submodule.subset_span ⟨(A,B),rfl⟩

omit [DecidableEq n] in
private theorem su_of_two_smul_mem {A : ActualSU n} (h : (2 : ℝ) • A ∈ suBracketSpan n) :
    A ∈ suBracketSpan n := by
  have e := (suBracketSpan n).smul_mem (1/2 : ℝ) h
  rwa [smul_smul, show (1/2 : ℝ) * 2 = 1 by norm_num, one_smul] at e

theorem unitF_mem_su_span (i j : n) : unitF i j ∈ suBracketSpan n := by
  by_cases h : i = j
  · subst j
    rw [unitF_diag]
    exact (suBracketSpan n).zero_mem
  · apply su_of_two_smul_mem
    rw [← su_bracket_GH i j h]
    exact su_bracket_mem_span _ _

theorem unitG_mem_su_span (i j : n) : unitG i j ∈ suBracketSpan n := by
  by_cases h : i = j
  · subst j
    rw [unitG_diag]
    exact (suBracketSpan n).zero_mem
  · apply su_of_two_smul_mem
    rw [← su_bracket_HF i j h]
    exact su_bracket_mem_span _ _

theorem unitH_mem_su_span (i j : n) : unitH i j ∈ suBracketSpan n := by
  by_cases h : i = j
  · subst j
    rw [unitH_diag]
    exact (suBracketSpan n).zero_mem
  · apply su_of_two_smul_mem
    rw [← su_bracket_FG i j h]
    exact su_bracket_mem_span _ _

/-- The original positive range of the special-unitary matrix algebra branch. -/
theorem su_perfect (hsize : 1 < Fintype.card n) : suBracketSpan n = ⊤ := by
  have hne : Nonempty n := Fintype.card_pos_iff.mp (lt_trans Nat.zero_lt_one hsize)
  obtain ⟨p⟩ := hne
  apply top_unique
  intro A _
  let S := suBracketSpan n
  rw [← su_elementary_decomposition A p]
  exact S.add_mem (S.smul_mem _ (S.add_mem
    (S.sum_mem fun i _ => S.sum_mem fun j _ => S.smul_mem _ (unitF_mem_su_span i j))
    (S.sum_mem fun i _ => S.sum_mem fun j _ => S.smul_mem _ (unitG_mem_su_span i j))))
    (S.sum_mem fun i _ => S.smul_mem _ (unitH_mem_su_span i p))

end CannasHarness.Smooth.Ch26SpecialUnitary

#print axioms CannasHarness.Smooth.Ch26SpecialUnitary.su_elementary_decomposition
#print axioms CannasHarness.Smooth.Ch26SpecialUnitary.su_perfect
