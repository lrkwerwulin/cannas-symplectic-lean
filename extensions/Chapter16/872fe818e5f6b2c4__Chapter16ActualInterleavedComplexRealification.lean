import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-! Exact determinant of the actual interleaved complex realification.
The conjugating block sends (x,y) to (x+i y,x-i y). No norm
transitivity, orientation implementation, or assumed positivity is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

noncomputable section
open Matrix
open scoped Matrix BigOperators ComplexConjugate

namespace CannasHarness.Ch16KahlerOverlap

variable {n : ℕ}
abbrev PairIndex (n : ℕ) := Fin n × Bool
local notation "Slots" => PairIndex n

def interleavedComplexRealification (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix Slots Slots ℝ :=
  fun s t => if s.2 then if t.2 then (A s.1 t.1).re else (A s.1 t.1).im
    else if t.2 then -(A s.1 t.1).im else (A s.1 t.1).re

def realificationComplexChangeBlock : Matrix Bool Bool ℂ :=
  fun b c => if c then (if b then -Complex.I else Complex.I) else 1

def realificationComplexChangeMatrix (n : ℕ) :
    Matrix (PairIndex n) (PairIndex n) ℂ :=
  fun s t => if s.1 = t.1 then realificationComplexChangeBlock s.2 t.2 else 0

def realificationEigenblock (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix Slots Slots ℂ :=
  fun s t => if s.2 then if t.2 then conj (A s.1 t.1) else 0
    else if t.2 then 0 else A s.1 t.1

def realificationSignSplit (n : ℕ) : PairIndex n ≃ Fin n ⊕ Fin n where
  toFun s := if s.2 then Sum.inr s.1 else Sum.inl s.1
  invFun s := s.elim (fun j => (j,false)) (fun j => (j,true))
  left_inv := by rintro ⟨j,b⟩; cases b <;> rfl
  right_inv := by intro s; cases s <;> rfl

theorem realificationEigenblock_det (A : Matrix (Fin n) (Fin n) ℂ) :
    (realificationEigenblock A).det = A.det * conj A.det := by
  let e := (realificationSignSplit n).symm
  have h : (realificationEigenblock A).submatrix e e =
      Matrix.fromBlocks A 0 0 (A.map (starRingEnd ℂ)) := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [← Matrix.det_submatrix_equiv_self e,h,Matrix.det_fromBlocks_zero₂₁]
  exact congrArg (A.det * ·) ((starRingEnd ℂ).map_det A).symm

theorem realificationComplexChangeBlock_det :
    realificationComplexChangeBlock.det = -2 * Complex.I := by
  have h : realificationComplexChangeBlock.submatrix finTwoEquiv finTwoEquiv =
      !![(1 : ℂ),Complex.I;1,-Complex.I] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [← Matrix.det_submatrix_equiv_self finTwoEquiv,h,Matrix.det_fin_two_of]
  ring

theorem realificationComplexChangeMatrix_det :
    (realificationComplexChangeMatrix n).det = (-2 * Complex.I)^n := by
  let e := Equiv.prodComm Bool (Fin n)
  have h : (realificationComplexChangeMatrix n).submatrix e e =
      Matrix.blockDiagonal (fun _ : Fin n => realificationComplexChangeBlock) := by
    ext i j
    obtain ⟨b,i⟩ := i
    obtain ⟨c,j⟩ := j
    by_cases h : i = j
    · subst j
      simp [e,realificationComplexChangeMatrix]
    · simp [e,realificationComplexChangeMatrix,h,Matrix.blockDiagonal_apply]
  rw [← Matrix.det_submatrix_equiv_self e,h,Matrix.det_blockDiagonal]
  simp [realificationComplexChangeBlock_det,Finset.prod_const]

theorem interleavedComplexRealification_diagram (A : Matrix (Fin n) (Fin n) ℂ) :
    realificationComplexChangeMatrix n * (interleavedComplexRealification A).map Complex.ofRealHom =
      realificationEigenblock A * realificationComplexChangeMatrix n := by
  ext s t
  obtain ⟨i,b⟩ := s
  obtain ⟨j,c⟩ := t
  cases b <;> cases c <;>
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.univ_bool,
      realificationComplexChangeMatrix,interleavedComplexRealification,realificationEigenblock,
      realificationComplexChangeBlock,ite_mul,mul_ite] <;>
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

theorem interleavedComplexRealification_det (A : Matrix (Fin n) (Fin n) ℂ) :
    (interleavedComplexRealification A).det = Complex.normSq A.det := by
  have he := congrArg Matrix.det (interleavedComplexRealification_diagram A)
  have hmap : ((interleavedComplexRealification A).map Complex.ofRealHom).det =
      ((interleavedComplexRealification A).det : ℂ) :=
    (Complex.ofRealHom.map_det (interleavedComplexRealification A)).symm
  rw [Matrix.det_mul,Matrix.det_mul,realificationEigenblock_det,
    hmap,realificationComplexChangeMatrix_det,Complex.mul_conj] at he
  have hP : (-2 * Complex.I : ℂ)^n ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have hB : ((interleavedComplexRealification A).det : ℂ) = (Complex.normSq A.det : ℂ) := by
    apply mul_left_cancel₀ hP
    exact he.trans (mul_comm _ _)
  exact Complex.ofReal_injective hB

theorem interleavedComplexRealification_det_pos (A : Matrix (Fin n) (Fin n) ℂ)
    (h : A.det ≠ 0) : 0 < (interleavedComplexRealification A).det := by
  rw [interleavedComplexRealification_det]
  exact Complex.normSq_pos.mpr h

#print axioms realificationEigenblock_det
#print axioms realificationComplexChangeBlock_det
#print axioms realificationComplexChangeMatrix_det
#print axioms interleavedComplexRealification_diagram
#print axioms interleavedComplexRealification_det
#print axioms interleavedComplexRealification_det_pos

end CannasHarness.Ch16KahlerOverlap
