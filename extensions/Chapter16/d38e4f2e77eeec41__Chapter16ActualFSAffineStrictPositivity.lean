import CannasHarness.Chapter16ActualFSAffineHermitianHessian
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm

/-! Positive definiteness of precisely the normalized real affine form:
finite complex Cauchy--Schwarz leaves a strict diagonal margin. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1580000
noncomputable section

open Set Function
open scoped BigOperators ContDiff ComplexConjugate
namespace CannasHarness.Ch16HW12Log

open Ch16ActualPotential Ch17ActualKahlerProduct

variable {n : ℕ}
local notation "V" => HW12ChartCoord n
local notation "Jm" => (modelJ V)
local notation "Qs" => (hw12OriginalAffineSquareSum (n := n))
local notation "ρ" => (hw12OriginalAffinePotential (n := n))
local notation "Hw" => (hw12FSFiniteHermitian (n := n))
local notation "Den" => (hw12FSAffineDenominator (n := n))

private theorem hw12FS_modelJ_coord (v : V) (j : Fin (n+1)) :
    (Jm v) j = Complex.I * v j := rfl

private theorem hw12FS_modelJ_sq (v : V) : Jm (Jm v) = -v := by
  change Complex.I • (Complex.I • v) = -v
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

theorem hw12FSFiniteHermitian_modelJ_right (z v : V) :
    Hw z (Jm v) = Complex.I * Hw z v := by
  unfold hw12FSFiniteHermitian
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hw12FS_modelJ_coord]
  ring

theorem hw12FSAffineSquareSum_modelJ (v : V) : Qs (Jm v) = Qs v := by
  unfold hw12OriginalAffineSquareSum
  apply Finset.sum_congr rfl
  intro j _
  rw [hw12FS_modelJ_coord, Complex.normSq_mul, Complex.normSq_I, one_mul]

theorem hw12FSFiniteHermitian_cauchy_schwarz (z v : V) :
    Complex.normSq (Hw z v) ≤ Qs z * Qs v := by
  have hA : ‖Hw z v‖ ≤ ∑ j, ‖z j‖ * ‖v j‖ := by
    unfold hw12FSFiniteHermitian
    simpa only [norm_mul, Complex.norm_conj] using
      norm_sum_le Finset.univ (fun j : Fin (n+1) => conj (z j) * v j)
  have hB : ‖Hw z v‖ ^ 2 ≤ (∑ j, ‖z j‖ * ‖v j‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg (fun _ _ =>
      mul_nonneg (norm_nonneg _) (norm_nonneg _)))).2 hA
  have hC := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j : Fin (n+1) => ‖z j‖) (fun j : Fin (n+1) => ‖v j‖)
  simpa only [Complex.sq_norm, hw12OriginalAffineSquareSum] using hB.trans hC

theorem hw12FSAffineSquareSum_pos (v : V) (hv : v ≠ 0) : 0 < Qs v := by
  have h : ∃ j, v j ≠ 0 := by
    by_contra h
    apply hv
    funext j
    by_contra h₀
    exact h ⟨j, h₀⟩
  obtain ⟨j,hj⟩ := h
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨j, Finset.mem_univ _, Complex.normSq_pos.mpr hj⟩

theorem hw12ActualAmbientFS_Hessian_value (z u v : V) :
    hw12ActualAmbientFS z ![u,v] = (1/4 : ℝ) *
      (fderiv ℝ (fderiv ℝ ρ) z v (Jm u) - fderiv ℝ (fderiv ℝ ρ) z u (Jm v)) := by
  change hw12ActualPotentialAltTwo ρ z ![u,v] = _
  have hρ : ContDiffOn ℝ ∞ ρ (univ : Set V) := hw12OriginalAffinePotential_smooth.contDiffOn
  rw [hw12ActualPotentialAltTwo_readout isOpen_univ hρ (mem_univ z),
    potentialTrueRealTwoForm_value]
  simp only [potentialTrueDC_derivative isOpen_univ hρ (mem_univ z)]
  ring

theorem hw12ActualAmbientFS_Hermitian_diagonal (z v : V) :
    hw12ActualAmbientFS z ![v,Jm v] =
      (Den z * Qs v - Complex.normSq (Hw z v)) / (Den z)^2 := by
  rw [hw12ActualAmbientFS_Hessian_value, hw12FS_modelJ_sq, map_neg]
  rw [hw12FSAffinePotential_Hessian z (Jm v) (Jm v), hw12FSAffinePotential_Hessian z v v,
    hw12FSFiniteHermitian_self_re (Jm v), hw12FSFiniteHermitian_self_re v,
    hw12FSAffineSquareSum_modelJ v, hw12FSFiniteHermitian_modelJ_right z v]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    Complex.normSq_apply]
  field_simp [(hw12OriginalAffineDenominator_pos z).ne']
  ring

theorem hw12ActualAmbientFS_diagonal_lower (z v : V) :
    Qs v / (Den z)^2 ≤ hw12ActualAmbientFS z ![v,Jm v] := by
  rw [hw12ActualAmbientFS_Hermitian_diagonal]
  refine (div_le_div_iff_of_pos_right (sq_pos_of_pos (hw12OriginalAffineDenominator_pos z))).2 ?_
  calc
    Qs v = Den z * Qs v - Qs z * Qs v := by unfold hw12FSAffineDenominator; ring
    _ ≤ Den z * Qs v - Complex.normSq (Hw z v) :=
      sub_le_sub_left (hw12FSFiniteHermitian_cauchy_schwarz z v) _

theorem hw12ActualAmbientFS_diagonal_pos (z v : V) (hv : v ≠ 0) :
    0 < hw12ActualAmbientFS z ![v,Jm v] :=
  (div_pos (hw12FSAffineSquareSum_pos v hv)
    (sq_pos_of_pos (hw12OriginalAffineDenominator_pos z))).trans_le
      (hw12ActualAmbientFS_diagonal_lower z v)

theorem hw12ActualAmbientFS_modelJ_invariant (z u v : V) :
    hw12ActualAmbientFS z ![Jm u,Jm v] = hw12ActualAmbientFS z ![u,v] := by
  have hρ : ContDiffOn ℝ ∞ ρ (univ : Set V) := hw12OriginalAffinePotential_smooth.contDiffOn
  rw [hw12ActualAmbientFS_Hessian_value, hw12ActualAmbientFS_Hessian_value,
    hw12FS_modelJ_sq, hw12FS_modelJ_sq, map_neg, map_neg,
    potential_true_Hessian_symmetric isOpen_univ hρ (mem_univ z) (Jm v) u,
    potential_true_Hessian_symmetric isOpen_univ hρ (mem_univ z) (Jm u) v]
  ring

#print axioms hw12FSFiniteHermitian_modelJ_right
#print axioms hw12FSAffineSquareSum_modelJ
#print axioms hw12FSFiniteHermitian_cauchy_schwarz
#print axioms hw12FSAffineSquareSum_pos
#print axioms hw12ActualAmbientFS_Hessian_value
#print axioms hw12ActualAmbientFS_Hermitian_diagonal
#print axioms hw12ActualAmbientFS_diagonal_lower
#print axioms hw12ActualAmbientFS_diagonal_pos
#print axioms hw12ActualAmbientFS_modelJ_invariant

end CannasHarness.Ch16HW12Log
