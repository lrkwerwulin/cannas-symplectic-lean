import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Complex.BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section

open Matrix Set
open scoped BigOperators
namespace CannasHarness.Smooth.HW08ActualMatrixGroups

abbrev RealBlockMat (ι : Type*) := Matrix (ι⊕ι) (ι⊕ι) ℝ
variable {ι : Type*}

/-- Real then imaginary coordinates, with the sign convention of Homework 8.2. -/
def complexMatrixRealBlock (C : Matrix ι ι ℂ) : RealBlockMat ι :=
  Matrix.fromBlocks (C.map Complex.re) (-(C.map Complex.im))
    (C.map Complex.im) (C.map Complex.re)

theorem complexMatrixRealBlock_injective :
    Function.Injective (complexMatrixRealBlock (ι:=ι)) := by
  intro C D h
  apply Matrix.ext
  intro i j
  apply Complex.ext
  · exact congrArg (fun Z : RealBlockMat ι => Z (.inl i) (.inl j)) h
  · exact congrArg (fun Z : RealBlockMat ι => Z (.inr i) (.inl j)) h

theorem complexMatrixRealBlock_star (C : Matrix ι ι ℂ) :
    complexMatrixRealBlock (star C)=(complexMatrixRealBlock C)ᵀ := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;>
    simp [complexMatrixRealBlock,Matrix.fromBlocks,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply,Complex.star_def]

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem complexMatrixRealBlock_one :
    complexMatrixRealBlock (1 : Matrix ι ι ℂ)=1 := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;> simp [complexMatrixRealBlock,Matrix.fromBlocks,Matrix.one_apply] <;> split <;> simp

omit [DecidableEq ι] in
private theorem matrix_re_mul (C D : Matrix ι ι ℂ) :
    (C*D).map Complex.re=C.map Complex.re*D.map Complex.re-C.map Complex.im*D.map Complex.im := by
  apply Matrix.ext
  intro i j
  simp [Matrix.mul_apply,Complex.mul_re,Finset.sum_sub_distrib]

omit [DecidableEq ι] in
private theorem matrix_im_mul (C D : Matrix ι ι ℂ) :
    (C*D).map Complex.im=C.map Complex.re*D.map Complex.im+C.map Complex.im*D.map Complex.re := by
  apply Matrix.ext
  intro i j
  simp [Matrix.mul_apply,Complex.mul_im,Finset.sum_add_distrib,add_comm]

omit [DecidableEq ι] in
theorem complexMatrixRealBlock_mul (C D : Matrix ι ι ℂ) :
    complexMatrixRealBlock (C*D)=complexMatrixRealBlock C*complexMatrixRealBlock D := by
  simp [complexMatrixRealBlock,Matrix.fromBlocks_multiply,matrix_re_mul,matrix_im_mul,
    sub_eq_add_neg,add_comm]

def complexMatrixRealBlockMonoidHom : Matrix ι ι ℂ →* RealBlockMat ι where
  toFun := complexMatrixRealBlock
  map_one' := complexMatrixRealBlock_one
  map_mul' := complexMatrixRealBlock_mul

theorem complexMatrixRealBlock_commutesJ (C : Matrix ι ι ℂ) :
    complexMatrixRealBlock C*Matrix.J ι ℝ=Matrix.J ι ℝ*complexMatrixRealBlock C := by
  simp [complexMatrixRealBlock,Matrix.J,Matrix.fromBlocks_multiply]

theorem exists_complexMatrixRealBlock_of_commutesJ (A : RealBlockMat ι)
    (h : A*Matrix.J ι ℝ=Matrix.J ι ℝ*A) : ∃ C : Matrix ι ι ℂ, complexMatrixRealBlock C=A := by
  let X := A.toBlocks₁₁
  let Y := A.toBlocks₂₁
  let Z := A.toBlocks₁₂
  let W := A.toBlocks₂₂
  have hA : Matrix.fromBlocks X Z Y W=A := Matrix.fromBlocks_toBlocks A
  have hh : Matrix.fromBlocks Z (-X) W (-Y)=Matrix.fromBlocks (-Y) (-W) X Z := by
    rw [←hA] at h
    simpa [Matrix.J,Matrix.fromBlocks_multiply] using h
  have hZ : Z=-Y := by
    apply Matrix.ext
    intro i j
    exact congrArg (fun B : RealBlockMat ι => B (.inl i) (.inl j)) hh
  have hW : W=X := by
    apply Matrix.ext
    intro i j
    exact congrArg (fun B : RealBlockMat ι => B (.inr i) (.inl j)) hh
  refine ⟨fun i j => ⟨X i j,Y i j⟩,?_⟩
  change Matrix.fromBlocks X (-Y) Y X=A
  simpa only [hZ,hW] using hA

theorem complexMatrixRealBlock_range_iff (A : RealBlockMat ι) :
    A ∈ Set.range (complexMatrixRealBlock (ι:=ι)) ↔ A*Matrix.J ι ℝ=Matrix.J ι ℝ*A := by
  constructor
  · rintro ⟨C,rfl⟩
    exact complexMatrixRealBlock_commutesJ C
  · exact exists_complexMatrixRealBlock_of_commutesJ A

def complexVectorRealBlock (z : ι→ℂ) : ι⊕ι→ℝ :=
  Sum.elim (fun i => (z i).re) (fun i => (z i).im)

omit [DecidableEq ι] in
theorem complexMatrixRealBlock_mulVec (C : Matrix ι ι ℂ) (z : ι→ℂ) :
    complexMatrixRealBlock C *ᵥ complexVectorRealBlock z=complexVectorRealBlock (C *ᵥ z) := by
  rw [complexMatrixRealBlock,Matrix.fromBlocks_mulVec]
  funext i
  cases i <;> simp [complexVectorRealBlock,Matrix.mulVec,dotProduct,Function.comp_def,
    Complex.mul_re,Complex.mul_im,Finset.sum_add_distrib,sub_eq_add_neg,add_comm]

#print axioms complexMatrixRealBlock_mulVec
#print axioms complexMatrixRealBlock_mul
#print axioms complexMatrixRealBlock_star
#print axioms complexMatrixRealBlock_range_iff
end CannasHarness.Smooth.HW08ActualMatrixGroups
