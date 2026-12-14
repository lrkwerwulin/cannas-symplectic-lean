import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The actual finite complex determinant has trace as its Fréchet
derivative at the identity, both complex-linearly and after restricting
scalars to the reals. This is proved by the finite signed Leibniz expansion:
after one slot is differentiated, a nonidentity permutation still has a
zero off-diagonal entry among the undifferentiated slots. -/

namespace CannasHarness.Smooth.Ch26SpecialUnitary

open Matrix Equiv
open scoped Matrix.Norms.Operator ContDiff
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {n : Type*}
local notation "Mat" => Matrix n n ℂ

def complexMatrixEntryCLM (i j : n) : Mat →L[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  cont := continuous_apply_apply i j

@[simp] theorem complexMatrixEntryCLM_apply (i j : n) (A : Mat) :
    complexMatrixEntryCLM i j A = A i j := rfl

variable [Fintype n]

def complexMatrixTraceCLM : Mat →L[ℂ] ℂ := ∑ i : n, complexMatrixEntryCLM i i

@[simp] theorem complexMatrixTraceCLM_apply (A : Mat) :
    complexMatrixTraceCLM A = A.trace := by
  simp [complexMatrixTraceCLM, Matrix.trace]

variable [DecidableEq n]

private theorem moved_index_away (σ : Equiv.Perm n) (hσ : σ ≠ 1) (i : n) :
    ∃ j : n, j ≠ i ∧ σ j ≠ j := by
  classical
  obtain ⟨j,hj⟩ : ∃ j : n, σ j ≠ j := by
    by_contra! hh
    exact hσ (Equiv.ext hh)
  by_cases he : j = i
  · subst j
    exact ⟨σ i,hj,fun hfix => hj (σ.injective hfix)⟩
  · exact ⟨j,he,hj⟩

private def detPermDerivativeAtOne (σ : Equiv.Perm n) : Mat →L[ℂ] ℂ :=
  ∑ i : n, (∏ j ∈ (Finset.univ : Finset n).erase i, (1 : Mat) (σ j) j) •
    complexMatrixEntryCLM (σ i) i

private theorem detPerm_derivative (σ : Equiv.Perm n) :
    HasFDerivAt (fun A : Mat => ∏ i : n, A (σ i) i) (detPermDerivativeAtOne σ) (1:Mat) := by
  exact HasFDerivAt.finsetProd (fun i _ => (complexMatrixEntryCLM (σ i) i).hasFDerivAt)

private theorem detPerm_derivative_zero (σ : Equiv.Perm n) (hσ : σ ≠ 1) :
    detPermDerivativeAtOne σ = 0 := by
  unfold detPermDerivativeAtOne
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨j,hji,hj⟩ := moved_index_away σ hσ i
  have hz : (∏ k ∈ (Finset.univ : Finset n).erase i, (1 : Mat) (σ k) k) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      (Matrix.one_apply_ne hj)
  rw [hz]
  apply ContinuousLinearMap.ext
  intro X
  change (0:ℂ) * X (σ i) i = 0
  exact zero_mul _

private theorem detPerm_derivative_one :
    detPermDerivativeAtOne (1 : Equiv.Perm n) = (complexMatrixTraceCLM : Mat →L[ℂ] ℂ) := by
  unfold detPermDerivativeAtOne complexMatrixTraceCLM
  apply Finset.sum_congr rfl
  intro i _
  have hp : (∏ j ∈ (Finset.univ : Finset n).erase i, (1 : Mat) ((1 : Equiv.Perm n) j) j) = 1 := by
    calc
      _ = ∏ _j ∈ (Finset.univ : Finset n).erase i, (1:ℂ) := by
        apply Finset.prod_congr rfl
        intro j _
        change (1:Mat) j j = 1
        exact Matrix.one_apply_eq j
      _ = 1 := by simp
  rw [hp]
  apply ContinuousLinearMap.ext
  intro X
  change (1:ℂ) * X i i = X i i
  exact one_mul _

local notation "ε " σ:arg => ((Equiv.Perm.sign σ : ℤ) : ℂ)

/-- The full, not merely directional, complex Fréchet derivative at I. -/
theorem actualComplexDet_hasFDerivAt_one :
    HasFDerivAt (fun A : Mat => A.det) complexMatrixTraceCLM (1:Mat) := by
  classical
  have h (σ : Equiv.Perm n) :
      HasFDerivAt (fun A : Mat => ε σ * ∏ i : n, A (σ i) i)
        (ε σ • detPermDerivativeAtOne σ) (1:Mat) :=
    (detPerm_derivative σ).const_mul (ε σ)
  have hh := HasFDerivAt.fun_sum (u := Finset.univ) (fun σ _ => h σ)
  have he : (∑ σ : Equiv.Perm n, ε σ • detPermDerivativeAtOne σ) = complexMatrixTraceCLM := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm n)]
    · rw [detPerm_derivative_one]
      have hsgn : ε (1 : Equiv.Perm n) = 1 := by simp
      rw [hsgn]
      apply ContinuousLinearMap.ext
      intro X
      change (1:ℂ) * complexMatrixTraceCLM X = complexMatrixTraceCLM X
      exact one_mul _
    · intro σ _ hσ
      rw [detPerm_derivative_zero σ hσ]
      apply ContinuousLinearMap.ext
      intro X
      change ε σ * (0:ℂ) = 0
      exact mul_zero _
    · intro hn
      exact (hn (Finset.mem_univ _)).elim
  have hefun : (fun A : Mat => ∑ σ : Equiv.Perm n, ε σ * ∏ i : n, A (σ i) i) =
      (fun A : Mat => A.det) := funext fun A => (Matrix.det_apply' A).symm
  rw [hefun] at hh
  exact hh.congr_fderiv he

theorem actualComplexDet_hasRealFDerivAt_one :
    HasFDerivAt (fun A : Mat => A.det) (complexMatrixTraceCLM.restrictScalars ℝ) (1:Mat) :=
  actualComplexDet_hasFDerivAt_one.restrictScalars ℝ

theorem actualComplexDet_im_hasRealFDerivAt_one :
    HasFDerivAt (fun A : Mat => A.det.im)
      (Complex.imCLM.comp (complexMatrixTraceCLM.restrictScalars ℝ)) (1:Mat) :=
  Complex.imCLM.hasFDerivAt.comp (1:Mat) actualComplexDet_hasRealFDerivAt_one

theorem actualComplexDet_contDiff_complex : ContDiff ℂ ∞ (fun A : Mat => A.det) := by
  classical
  simp only [Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  exact contDiff_const.mul (contDiff_prod fun i _ => (complexMatrixEntryCLM (σ i) i).contDiff)

theorem actualComplexDet_contDiff_real : ContDiff ℝ ∞ (fun A : Mat => A.det) :=
  actualComplexDet_contDiff_complex.restrict_scalars ℝ

#print axioms actualComplexDet_hasFDerivAt_one
#print axioms actualComplexDet_hasRealFDerivAt_one
#print axioms actualComplexDet_im_hasRealFDerivAt_one
#print axioms actualComplexDet_contDiff_complex
#print axioms actualComplexDet_contDiff_real

end
end CannasHarness.Smooth.Ch26SpecialUnitary
