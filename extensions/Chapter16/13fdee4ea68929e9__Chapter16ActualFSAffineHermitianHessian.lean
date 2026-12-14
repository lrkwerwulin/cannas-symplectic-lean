import CannasHarness.Chapter16ActualHW12AmbientFSForm
import Mathlib.Data.Complex.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The ordinary quotient uses the finite complex pi model, not
a replacement Euclidean norm model. The square sum, Hermitian coefficients
and both real Fréchet derivatives below are on that literal chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1470000
noncomputable section

open Set Function
open scoped BigOperators ContDiff ComplexConjugate Topology
namespace CannasHarness.Ch16HW12Log

variable {n : ℕ}
local notation "V" => HW12ChartCoord n
local notation "Cov" => (V →L[ℝ] ℝ)
local notation "Qs" => (hw12OriginalAffineSquareSum (n := n))
local notation "ρ" => (hw12OriginalAffinePotential (n := n))

def hw12FSFiniteHermitian (z v : V) : ℂ :=
  ∑ j, conj (z j) * v j

local notation "Hw" => (hw12FSFiniteHermitian (n := n))

abbrev hw12FSAffineDenominator (z : V) : ℝ := Qs z + 1

local notation "Den" => (hw12FSAffineDenominator (n := n))

private def hw12FSRealCoordinate (j : Fin (n+1)) : Cov :=
  Complex.reCLM.comp ((hw12Coordinate j).restrictScalars ℝ)

private def hw12FSImagCoordinate (j : Fin (n+1)) : Cov :=
  Complex.imCLM.comp ((hw12Coordinate j).restrictScalars ℝ)

def hw12FSRealHermitianCovector (z : V) : Cov :=
  ∑ j, ((z j).re • hw12FSRealCoordinate j + (z j).im • hw12FSImagCoordinate j)

theorem hw12FSRealHermitianCovector_apply (z v : V) :
    hw12FSRealHermitianCovector z v = (Hw z v).re := by
  unfold hw12FSRealHermitianCovector hw12FSFiniteHermitian
  rw [_root_.sum_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (z j).re * (v j).re + (z j).im * (v j).im = (conj (z j) * v j).re
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem hw12FSFiniteHermitian_re_symm (z v : V) : (Hw z v).re = (Hw v z).re := by
  unfold hw12FSFiniteHermitian
  simp only [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem hw12FSFiniteHermitian_self_re (v : V) : (Hw v v).re = Qs v := by
  unfold hw12FSFiniteHermitian hw12OriginalAffineSquareSum
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

private theorem hw12FS_normSq_coord_hasFDerivAt (z : V) (j : Fin (n+1)) :
    HasFDerivAt (fun y : V => Complex.normSq (y j))
      ((2 : ℝ) • ((z j).re • hw12FSRealCoordinate j + (z j).im • hw12FSImagCoordinate j)) z := by
  let X : Cov := hw12FSRealCoordinate j
  let Y : Cov := hw12FSImagCoordinate j
  have hr : HasFDerivAt (X : V → ℝ) X z := X.hasFDerivAt
  have hi : HasFDerivAt (Y : V → ℝ) Y z := Y.hasFDerivAt
  have h := (hr.mul hr).add (hi.mul hi)
  have hL : (X z • X + X z • X) + (Y z • Y + Y z • Y) = (2 : ℝ) • (X z • X + Y z • Y) := by
    ext u
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  rw [hL] at h
  exact h

theorem hw12FSAffineDenominator_hasFDerivAt (z : V) :
    HasFDerivAt Den ((2 : ℝ) • hw12FSRealHermitianCovector z) z := by
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hw12FS_normSq_coord_hasFDerivAt z j)
  have h := hs.add (hasFDerivAt_const (1 : ℝ) z)
  change HasFDerivAt Den
    ((∑ j, (2 : ℝ) • ((z j).re • hw12FSRealCoordinate j +
      (z j).im • hw12FSImagCoordinate j)) + 0) z at h
  rw [add_zero, ← Finset.smul_sum] at h
  exact h

theorem hw12FSAffineDenominator_fderiv (z u : V) :
    fderiv ℝ Den z u = 2 * (Hw z u).re := by
  rw [(hw12FSAffineDenominator_hasFDerivAt z).fderiv]
  change 2 * hw12FSRealHermitianCovector z u = _
  rw [hw12FSRealHermitianCovector_apply]

theorem hw12FSAffinePotential_fderiv (z u : V) :
    fderiv ℝ ρ z u = 2 * (Hw z u).re / Den z := by
  have h := (hw12FSAffineDenominator_hasFDerivAt z).log (hw12OriginalAffineDenominator_pos z).ne'
  have h' : HasFDerivAt ρ ((Den z)⁻¹ • ((2 : ℝ) • hw12FSRealHermitianCovector z)) z := h
  rw [h'.fderiv]
  change (Den z)⁻¹ * (2 * hw12FSRealHermitianCovector z u) = _
  rw [hw12FSRealHermitianCovector_apply, div_eq_mul_inv]
  ring

theorem hw12FSAffinePotential_Hessian (z u v : V) :
    fderiv ℝ (fderiv ℝ ρ) z u v =
      2 * (Hw u v).re / Den z - 4 * (Hw z u).re * (Hw z v).re / (Den z)^2 := by
  let N : Cov := (2 : ℝ) • hw12FSRealHermitianCovector v
  have hEq : (fun y : V => fderiv ℝ ρ y v) = fun y : V => (Den y)⁻¹ • N y := by
    funext y
    rw [hw12FSAffinePotential_fderiv]
    change _ = (Den y)⁻¹ * (2 * hw12FSRealHermitianCovector v y)
    rw [hw12FSRealHermitianCovector_apply, hw12FSFiniteHermitian_re_symm v y, div_eq_mul_inv]
    ring
  have hsm : ContDiffOn ℝ ∞ (fderiv ℝ ρ) (univ : Set V) :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_univ).mp hw12OriginalAffinePotential_smooth.contDiffOn).2
  have hd : DifferentiableAt ℝ (fderiv ℝ ρ) z :=
    (contDiffOn_univ.mp hsm).differentiable (by simp) z
  let P : Cov →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hEval := P.hasFDerivAt.comp z hd.hasFDerivAt
  have hRead : fderiv ℝ (fun y : V => fderiv ℝ ρ y v) z u =
      fderiv ℝ (fderiv ℝ ρ) z u v := DFunLike.congr_fun hEval.fderiv u
  have hInv := (hasFDerivAt_inv (hw12OriginalAffineDenominator_pos z).ne').comp z
    (hw12FSAffineDenominator_hasFDerivAt z)
  change HasFDerivAt (fun y : V => (Den y)⁻¹) _ z at hInv
  have hProd := hInv.fun_smul N.hasFDerivAt
  rw [← hRead, hEq, hProd.fderiv]
  change (Den z)⁻¹ * (2 * hw12FSRealHermitianCovector v u) +
    ((2 * hw12FSRealHermitianCovector z u) * (-(Den z ^ 2)⁻¹)) *
      (2 * hw12FSRealHermitianCovector v z) = _
  rw [hw12FSRealHermitianCovector_apply, hw12FSRealHermitianCovector_apply,
    hw12FSRealHermitianCovector_apply, hw12FSFiniteHermitian_re_symm v u,
    hw12FSFiniteHermitian_re_symm v z]
  simp only [div_eq_mul_inv]
  ring

#print axioms hw12FSFiniteHermitian
#print axioms hw12FSRealHermitianCovector_apply
#print axioms hw12FSFiniteHermitian_re_symm
#print axioms hw12FSFiniteHermitian_self_re
#print axioms hw12FSAffineDenominator_hasFDerivAt
#print axioms hw12FSAffineDenominator_fderiv
#print axioms hw12FSAffinePotential_fderiv
#print axioms hw12FSAffinePotential_Hessian

end CannasHarness.Ch16HW12Log
