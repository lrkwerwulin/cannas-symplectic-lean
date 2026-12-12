import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Real.Sqrt

/-! A determinant factorization in phase, reduced, and moment order.
The mixed reduced-to-moment and moment-to-moment blocks may be arbitrary.
Only the signed phase pairings and the actual residual matrix enter the
absolute density; no Schur complement or invertibility is postulated. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea

variable {I J : Type*}

/-- Interchange the phase and moment column slots, retaining the reduced slots. -/
def actualCoareaExchange (I J : Type*) : (I ⊕ (J ⊕ I)) ≃ (I ⊕ (J ⊕ I)) where
  toFun := Sum.elim (fun i => Sum.inr (Sum.inr i)) (Sum.elim (fun j => Sum.inr (Sum.inl j)) Sum.inl)
  invFun := Sum.elim (fun i => Sum.inr (Sum.inr i)) (Sum.elim (fun j => Sum.inr (Sum.inl j)) Sum.inl)
  left_inv := by rintro (i | j | k) <;> rfl
  right_inv := by rintro (i | j | k) <;> rfl

abbrev ActualCoareaSlot (I J : Type*) := I ⊕ (J ⊕ I)

def actualPhaseMomentBlock (A : Matrix (ActualCoareaSlot I J) (ActualCoareaSlot I J) ℝ) :
    Matrix I I ℝ := fun i j => A (.inl i) (.inr (.inr j))

def actualCoareaReducedBlock (A : Matrix (ActualCoareaSlot I J) (ActualCoareaSlot I J) ℝ) :
    Matrix J J ℝ := fun i j => A (.inr (.inl i)) (.inr (.inl j))

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem actual_phase_moment_abs_skew_det
    (A : Matrix (ActualCoareaSlot I J) (ActualCoareaSlot I J) ℝ)
    (hskew : A.transpose = -A)
    (hpp : ∀ i j, A (.inl i) (.inl j) = 0)
    (hpr : ∀ i j, A (.inl i) (.inr (.inl j)) = 0) :
    |A.det| = |(actualPhaseMomentBlock A).det| ^ 2 * |(actualCoareaReducedBlock A).det| := by
  let P := actualPhaseMomentBlock A
  let Q := actualCoareaReducedBlock A
  let U : Matrix J I ℝ := fun j i => A (.inr (.inl j)) (.inr (.inr i))
  let V : Matrix I I ℝ := fun i j => A (.inr (.inr i)) (.inr (.inr j))
  let W : Matrix I J ℝ := fun i j => A (.inr (.inr i)) (.inr (.inl j))
  let B : Matrix (J ⊕ I) I ℝ := Sum.elim U V
  let S := Matrix.fromBlocks Q (0 : Matrix J I ℝ) W (-P.transpose)
  have hs (i j : ActualCoareaSlot I J) : A j i = -A i j :=
    congrArg (fun M : Matrix (ActualCoareaSlot I J) (ActualCoareaSlot I J) ℝ => M i j) hskew
  have hmat : A.submatrix (Equiv.refl _) (actualCoareaExchange I J) =
      Matrix.fromBlocks P 0 B S := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j)
    · rfl
    · exact hpr i j
    · exact hpp i j
    · rfl
    · rfl
    · change A (.inr (.inl i)) (.inl j) = 0
      rw [hs (.inl j) (.inr (.inl i)), hpr, neg_zero]
    · rfl
    · rfl
    · exact hs (.inl j) (.inr (.inr i))
  rw [←Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl _) (actualCoareaExchange I J) A,
    hmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂, abs_mul, abs_mul,
    Matrix.det_neg, Matrix.det_transpose, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  change |P.det| * (|Q.det| * |P.det|) = |P.det| ^ 2 * |Q.det|
  ring

/-- Exact density identity, with the absolute transverse determinant.
Both nonnegative determinants hold for the genuine symplectic frames below. -/
theorem actual_phase_moment_sqrt_skew_det
    (A : Matrix (ActualCoareaSlot I J) (ActualCoareaSlot I J) ℝ)
    (hskew : A.transpose = -A)
    (hpp : ∀ i j, A (.inl i) (.inl j) = 0)
    (hpr : ∀ i j, A (.inl i) (.inr (.inl j)) = 0)
    (hA : 0 ≤ A.det) (hQ : 0 ≤ (actualCoareaReducedBlock A).det) :
    Real.sqrt A.det = |(actualPhaseMomentBlock A).det| * Real.sqrt (actualCoareaReducedBlock A).det := by
  have h := actual_phase_moment_abs_skew_det A hskew hpp hpr
  rw [abs_of_nonneg hA, abs_of_nonneg hQ] at h
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_abs]

#print axioms actual_phase_moment_abs_skew_det
#print axioms actual_phase_moment_sqrt_skew_det
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
