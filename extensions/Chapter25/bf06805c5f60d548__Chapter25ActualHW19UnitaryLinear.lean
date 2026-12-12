import CannasHarness.Chapter25ActualHW19UnitaryBase
import CannasHarness.Chapter25ActualHW19ComplexStandardForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Complex.BigOperators

/-! Literal matrix action and its real block description; standard
symplectic invariance and the sign of the printed infinitesimal function. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator BigOperators
open ContinuousLinearMap
namespace CannasHarness.Smooth.Ch25HW19Unitary
open Ch25HW19Weights
attribute [local instance] matrixFiniteReal

variable {ι : Type} [Fintype ι]
local notation "M" => Matrix ι ι ℂ
local notation "V" => (ι → ℂ)
local notation "Vᵣ" => (ι → ℝ)
local notation "K" => UnitaryModel ι

/-- Hermitian pairing, conjugate-linear in the first argument. -/
def vectorHerm (u v : V) : ℂ := star u ⬝ᵥ v

theorem vectorHerm_conj (u v : V) : star (vectorHerm u v) = vectorHerm v u :=
  (Matrix.star_dotProduct v u).symm

theorem vectorHerm_mat_left (A : M) (u v : V) :
    vectorHerm (A *ᵥ u) v = vectorHerm u (Aᴴ *ᵥ v) := by
  unfold vectorHerm
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

theorem standardForm_eq_im_vectorHerm (p u v : V) :
    Form.eval₂ (actualComplexStandardSymplectic ι).form p u v = (vectorHerm u v).im := by
  rw [actualComplexStandardSymplectic_eval,vectorHerm,dotProduct,Complex.im_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.star_apply,Complex.star_def,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem vectorHerm_neg_right (u v : V) : vectorHerm u (-v) = -vectorHerm u v :=
  dotProduct_neg _ _

section actualAction
variable [DecidableEq ι]
local notation "U" => Matrix.unitaryGroup ι ℂ

theorem vectorHerm_unitary_invariant (g : U) (u v : V) :
    vectorHerm ((g:M) *ᵥ u) ((g:M) *ᵥ v) = vectorHerm u v := by
  rw [vectorHerm_mat_left,Matrix.mulVec_mulVec]
  have hg : (g:M)ᴴ * (g:M) = 1 := (Unitary.mem_iff.mp g.property).1
  rw [hg,Matrix.one_mulVec]

theorem standardForm_unitary_invariant (g : U) (p u v : V) :
    Form.eval₂ (actualComplexStandardSymplectic ι).form ((g:M) *ᵥ p)
      ((g:M) *ᵥ u) ((g:M) *ᵥ v) = Form.eval₂ (actualComplexStandardSymplectic ι).form p u v := by
  simp only [standardForm_eq_im_vectorHerm,vectorHerm_unitary_invariant]
end actualAction

/-- Genuine continuous bilinear matrix multiplication on the column vectors. -/
def matVecBilin : M →L[ℝ] V →L[ℝ] V :=
  ((LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] V) ≃ₗ[ℝ] (V →L[ℝ] V)).toLinearMap.comp
    (Matrix.mulVecBilin ℝ ℝ)).toContinuousLinearMap

@[simp] theorem matVecBilin_apply (A : M) (z : V) : matVecBilin A z = A *ᵥ z := rfl

def vectorRe (z : V) : Vᵣ := fun i => (z i).re
def vectorIm (z : V) : Vᵣ := fun i => (z i).im
def matrixRe (A : M) : Matrix ι ι ℝ := A.map Complex.re
def matrixIm (A : M) : Matrix ι ι ℝ := A.map Complex.im

/-- The actual real part of the action is hx−ky, for h=Re g and k=Im g. -/
theorem mulVec_real_part (A : M) (z : V) :
    vectorRe (A *ᵥ z) = matrixRe A *ᵥ vectorRe z - matrixIm A *ᵥ vectorIm z := by
  funext i
  simp only [vectorRe,vectorIm,matrixRe,matrixIm,Matrix.mulVec,Matrix.map_apply,
    dotProduct,Complex.re_sum,Complex.mul_re,Pi.sub_apply,Finset.sum_sub_distrib]

/-- The other block is kx+hy. These formulas give the literal
(h,-k;k,h) real-linear matrix on the standard realification. -/
theorem mulVec_imag_part (A : M) (z : V) :
    vectorIm (A *ᵥ z) = matrixIm A *ᵥ vectorRe z + matrixRe A *ᵥ vectorIm z := by
  funext i
  simp only [vectorRe,vectorIm,matrixRe,matrixIm,Matrix.mulVec,Matrix.map_apply,
    dotProduct,Complex.im_sum,Complex.mul_im,Pi.add_apply,Finset.sum_add_distrib]
  ring

theorem skew_real_transpose (X : K) : (matrixRe (X:M))ᵀ = -matrixRe (X:M) := by
  ext i j
  have hx := congrArg (fun A : M => (A i j).re) (skew_coe_adj X)
  exact hx

theorem skew_imag_transpose (X : K) : (matrixIm (X:M))ᵀ = matrixIm (X:M) := by
  ext i j
  have hx := congrArg (fun A : M => (A i j).im) (skew_coe_adj X)
  have hh : -((X:M) j i).im = -((X:M) i j).im := hx
  exact neg_injective hh

theorem im_vectorHerm_formula (z w : V) :
    (vectorHerm z w).im = (vectorRe z ⬝ᵥ vectorIm w) - (vectorIm z ⬝ᵥ vectorRe w) := by
  simp only [vectorHerm,dotProduct,Complex.im_sum,Pi.star_apply,Complex.star_def,
    Complex.mul_im,Complex.conj_re,Complex.conj_im,vectorRe,vectorIm]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The scalar Hamiltonian in the printed hint, independently of the
incorrect sign in the matrix formula paired by the positive trace metric. -/
theorem printedHint_real_formula (X : K) (z : V) :
    ((Complex.I / 2) * vectorHerm z ((X:M) *ᵥ z)).re =
      -(1/2 : ℝ) * (vectorRe z ⬝ᵥ (matrixIm (X:M) *ᵥ vectorRe z)) +
      (vectorIm z ⬝ᵥ (matrixRe (X:M) *ᵥ vectorRe z)) -
      (1/2 : ℝ) * (vectorIm z ⬝ᵥ (matrixIm (X:M) *ᵥ vectorIm z)) := by
  have ht : (vectorRe z ⬝ᵥ (matrixRe (X:M) *ᵥ vectorIm z)) =
      -(vectorIm z ⬝ᵥ (matrixRe (X:M) *ᵥ vectorRe z)) := by
    rw [← Matrix.dotProduct_transpose_mulVec,skew_real_transpose,Matrix.neg_mulVec,dotProduct_neg]
  have hi : ((Complex.I / 2 : ℂ)).im = (1/2 : ℝ) := by norm_num [Complex.div_im]
  have hr : ((Complex.I / 2 : ℂ)).re = 0 := by norm_num [Complex.div_re]
  rw [Complex.mul_re,hr,hi,im_vectorHerm_formula,mulVec_imag_part,mulVec_real_part,
    dotProduct_add,dotProduct_sub,ht]
  ring

#print axioms standardForm_eq_im_vectorHerm
#print axioms standardForm_unitary_invariant
#print axioms matVecBilin
#print axioms mulVec_real_part
#print axioms mulVec_imag_part
#print axioms printedHint_real_formula
end CannasHarness.Smooth.Ch25HW19Unitary
