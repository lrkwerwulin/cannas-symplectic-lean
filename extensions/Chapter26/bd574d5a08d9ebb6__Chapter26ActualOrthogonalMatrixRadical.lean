import CannasHarness.Chapter26ActualOrthogonalMatrixBracket
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Real skew matrices have the positive invariant trace pairing. In
size at least three, their perfect bracket therefore gives zero center
and zero solvable radical, proved for the literal invariant submodules. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Matrix BigOperators
open Set Matrix
namespace CannasHarness.Smooth.Ch26Orthogonal

variable {n : Type*} [Fintype n]

private theorem skewBracket_antisymm (A B : ActualSkew n) :
    actualSkewBracket A B = -actualSkewBracket B A := by
  apply Subtype.ext
  change A.val*B.val-B.val*A.val = -(B.val*A.val-A.val*B.val)
  rw [neg_sub]

private theorem skewBracket_add_right (A B C : ActualSkew n) :
    actualSkewBracket A (B+C) = actualSkewBracket A B + actualSkewBracket A C := by
  apply Subtype.ext
  change A.val*(B.val+C.val)-(B.val+C.val)*A.val =
    (A.val*B.val-B.val*A.val)+(A.val*C.val-C.val*A.val)
  noncomm_ring

private theorem skewBracket_smul_right (t : ℝ) (A B : ActualSkew n) :
    actualSkewBracket A (t • B) = t • actualSkewBracket A B := by
  apply Subtype.ext
  change A.val*(t • B.val)-(t • B.val)*A.val = t • (A.val*B.val-B.val*A.val)
  rw [Matrix.mul_smul,Matrix.smul_mul,smul_sub]

private theorem skewBracket_derivation (A B C : ActualSkew n) :
    actualSkewBracket A (actualSkewBracket B C) =
      actualSkewBracket (actualSkewBracket A B) C + actualSkewBracket B (actualSkewBracket A C) := by
  apply Subtype.ext
  simp only [actualSkewBracket_value,Submodule.coe_add]
  noncomm_ring

private def skewAdjointLinear (A : ActualSkew n) : ActualSkew n →ₗ[ℝ] ActualSkew n where
  toFun := actualSkewBracket A
  map_add' := skewBracket_add_right A
  map_smul' := fun t b => skewBracket_smul_right t A b

/-- The actual positive invariant trace form on real skew matrices. -/
def actualSkewTraceInner (A B : ActualSkew n) : ℝ := -Matrix.trace (A.val*B.val)

private def skewTraceInnerLinear (Z : ActualSkew n) : ActualSkew n →ₗ[ℝ] ℝ where
  toFun := fun A => actualSkewTraceInner A Z
  map_add' := by
    intro A B
    change -Matrix.trace ((A.val+B.val)*Z.val) =
      -Matrix.trace (A.val*Z.val) + -Matrix.trace (B.val*Z.val)
    rw [add_mul,Matrix.trace_add,neg_add]
  map_smul' := by
    intro r A
    change -Matrix.trace ((r • A.val)*Z.val) = r • (-Matrix.trace (A.val*Z.val))
    rw [Matrix.smul_mul,Matrix.trace_smul,smul_neg]

theorem actual_skew_trace_adjoint (A B C : ActualSkew n) :
    actualSkewTraceInner (actualSkewBracket A B) C =
      -actualSkewTraceInner B (actualSkewBracket A C) := by
  unfold actualSkewTraceInner
  simp only [actualSkewBracket_value,sub_mul,mul_sub,Matrix.trace_sub,neg_neg,←Matrix.mul_assoc]
  rw [Matrix.trace_mul_cycle B.val C.val A.val]
  ring

theorem actual_skew_trace_square (A : ActualSkew n) :
    actualSkewTraceInner A A = ∑ i : n, ∑ j : n, (A.val j i)^2 := by
  unfold actualSkewTraceInner
  have hA := (actualSkew_mem n).mp A.property
  rw [←Matrix.trace_neg,←neg_mul,←hA]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply,pow_two]

theorem actual_skew_trace_positive_definite (A : ActualSkew n)
    (h : actualSkewTraceInner A A = 0) : A = 0 := by
  rw [actual_skew_trace_square] at h
  have hn (i : n) : 0 ≤ ∑ j : n, (A.val j i)^2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg (A.val j i))
  have hi := (Fintype.sum_eq_zero_iff_of_nonneg hn).mp h
  apply Subtype.ext
  ext i j
  have hJ : (∑ k : n, (A.val k j)^2) = 0 := congrFun hi j
  have hk := (Fintype.sum_eq_zero_iff_of_nonneg (fun k : n => sq_nonneg (A.val k j))).mp hJ
  have hj : (A.val i j)^2 = 0 := congrFun hk i
  change (A.val i j : ℝ) = 0
  rw [pow_two,mul_eq_zero] at hj
  exact hj.elim id id

/-- These are actual invariant real matrix subspaces for the skew
commutator, i.e. the Lie ideals of the real skew-symmetric matrices. -/
def ActualSkewIdeal (S : Submodule ℝ (ActualSkew n)) : Prop :=
  ∀ (A B : ActualSkew n), B ∈ S → actualSkewBracket A B ∈ S

def actualSkewDerived (S : Submodule ℝ (ActualSkew n)) : Submodule ℝ (ActualSkew n) :=
  Submodule.span ℝ (range (fun AB : S × S => actualSkewBracket AB.1.val AB.2.val))

def actualSkewDerivedSeries : ℕ → Submodule ℝ (ActualSkew n) → Submodule ℝ (ActualSkew n)
  | 0, S => S
  | k+1, S => actualSkewDerivedSeries k (actualSkewDerived S)

private theorem actualSkewDerived_contains {S : Submodule ℝ (ActualSkew n)}
    {A B : ActualSkew n} (hA : A ∈ S) (hB : B ∈ S) : actualSkewBracket A B ∈ actualSkewDerived S :=
  Submodule.subset_span ⟨(⟨A,hA⟩,⟨B,hB⟩),rfl⟩

theorem actualSkewDerived_isIdeal {S : Submodule ℝ (ActualSkew n)} (hS : ActualSkewIdeal S) :
    ActualSkewIdeal (actualSkewDerived S) := by
  intro A B hB
  let D := actualSkewDerived S
  have hle : D ≤ D.comap (skewAdjointLinear A) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨X,Y⟩,rfl⟩
    change actualSkewBracket A (actualSkewBracket X.val Y.val) ∈ D
    rw [skewBracket_derivation]
    exact D.add_mem (actualSkewDerived_contains (hS A X.val X.property) Y.property)
      (actualSkewDerived_contains X.property (hS A Y.val Y.property))
  exact hle hB

/-- The center of the actual skew-matrix algebra is zero in size ≥3. -/
theorem actual_skew_center_zero [DecidableEq n] (hsize : 2 < Fintype.card n)
    (Z : ActualSkew n) (hZ : ∀ A, actualSkewBracket A Z = 0) : Z = 0 := by
  let L := skewTraceInnerLinear Z
  have hL : (actualSkewCommutatorSpan (n := n)) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨A,B⟩,rfl⟩
    change actualSkewTraceInner (actualSkewBracket A B) Z = 0
    rw [actual_skew_trace_adjoint,hZ]
    simp [actualSkewTraceInner]
  rw [actual_so_brackets_span hsize] at hL
  exact actual_skew_trace_positive_definite Z (hL (Submodule.mem_top (x := Z)))

private theorem actual_skew_abelian_ideal_zero [DecidableEq n] (hsize : 2 < Fintype.card n)
    (S : Submodule ℝ (ActualSkew n)) (hS : ActualSkewIdeal S)
    (ha : ∀ A B, A ∈ S → B ∈ S → actualSkewBracket A B = 0) : S = ⊥ := by
  apply eq_bot_iff.mpr
  intro Z hZ
  rw [Submodule.mem_bot]
  apply actual_skew_center_zero hsize
  intro A
  let B := actualSkewBracket Z A
  have hB : B ∈ S := by
    change actualSkewBracket Z A ∈ S
    rw [skewBracket_antisymm Z A]
    exact S.neg_mem (hS A Z hZ)
  have h : actualSkewTraceInner B B = 0 := by
    change actualSkewTraceInner (actualSkewBracket Z A) B = 0
    rw [actual_skew_trace_adjoint,ha Z B hZ hB]
    simp [actualSkewTraceInner]
  rw [skewBracket_antisymm A Z,show actualSkewBracket Z A = 0 from actual_skew_trace_positive_definite B h,neg_zero]

/-- Ordinary semisimplicity of the actual real skew-matrix algebra in
size ≥3: every genuine solvable matrix Lie ideal is zero. This is not
deduced from perfectness alone. -/
theorem actual_skew_solvable_ideal_zero [DecidableEq n] (hsize : 2 < Fintype.card n)
    (S : Submodule ℝ (ActualSkew n)) (hS : ActualSkewIdeal S)
    (hsolvable : ∃ k : ℕ, actualSkewDerivedSeries k S = ⊥) : S = ⊥ := by
  obtain ⟨k,hk⟩ := hsolvable
  induction k generalizing S with
  | zero => exact hk
  | succ k ih =>
      have he := ih (actualSkewDerived S) (actualSkewDerived_isIdeal hS) hk
      apply actual_skew_abelian_ideal_zero hsize S hS
      intro A B hA hB
      have hmem := actualSkewDerived_contains hA hB
      rwa [he,Submodule.mem_bot] at hmem

#print axioms actual_skew_trace_adjoint
#print axioms actual_skew_trace_positive_definite
#print axioms actual_skew_center_zero
#print axioms actual_skew_solvable_ideal_zero
end CannasHarness.Smooth.Ch26Orthogonal
