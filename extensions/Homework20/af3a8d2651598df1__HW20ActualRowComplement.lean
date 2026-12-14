import CannasHarness.HW20ActualRowSlice
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Actual orthonormal complement to a rectangular row frame. We use
the literal matrices in their finite complex Euclidean spaces. In
particular the complement rank is derived from AAᴴ=I, not supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000

noncomputable section

open Function Set
open scoped Matrix InnerProductSpace
open WithLp

namespace CannasHarness.Smooth.HW20ActualRowComplement

open CannasHarness.Smooth.HW20ActualRowSlice

variable {α β γ : Type*}

def actualFrameEuclideanLin [Fintype β] (A : Matrix α β ℂ) :
    EuclideanSpace ℂ β →ₗ[ℂ] EuclideanSpace ℂ α := by
  classical
  exact Matrix.toLpLin 2 2 A

def actualFrameEuclideanMatrix [Fintype β]
    (L : EuclideanSpace ℂ β →ₗ[ℂ] EuclideanSpace ℂ α) : Matrix α β ℂ := by
  classical
  exact (Matrix.toLpLin 2 2).symm L

theorem actualFrameEuclideanLin_apply [Fintype β] (A : Matrix α β ℂ) (x : EuclideanSpace ℂ β) :
    actualFrameEuclideanLin A x = toLp 2 (A *ᵥ ofLp x) := rfl

theorem actualFrameEuclideanLin_matrix [Fintype β]
    (L : EuclideanSpace ℂ β →ₗ[ℂ] EuclideanSpace ℂ α) :
    actualFrameEuclideanLin (actualFrameEuclideanMatrix L) = L := by
  classical
  exact (Matrix.toLpLin 2 2).apply_symm_apply L

theorem actualFrameEuclideanLin_injective [Fintype β] :
    Injective (actualFrameEuclideanLin : Matrix α β ℂ →
      EuclideanSpace ℂ β →ₗ[ℂ] EuclideanSpace ℂ α) := by
  classical
  exact (Matrix.toLpLin 2 2).injective

theorem actualFrameEuclideanLin_mul [Fintype β] [Fintype γ]
    (A : Matrix α β ℂ) (B : Matrix β γ ℂ) :
    actualFrameEuclideanLin (A * B) = (actualFrameEuclideanLin A).comp (actualFrameEuclideanLin B) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply,actualFrameEuclideanLin_apply,Matrix.mulVec_mulVec]

theorem actualFrameEuclideanLin_one [Fintype α] [DecidableEq α] :
    actualFrameEuclideanLin (1 : Matrix α α ℂ) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp only [actualFrameEuclideanLin_apply,Matrix.one_mulVec,toLp_ofLp,LinearMap.id_apply]

theorem actualFrameEuclideanLin_zero [Fintype β] :
    actualFrameEuclideanLin (0 : Matrix α β ℂ) = 0 := by
  apply LinearMap.ext
  intro x
  simp only [actualFrameEuclideanLin_apply,Matrix.zero_mulVec,toLp_zero,LinearMap.zero_apply]

theorem actualFrameEuclideanLin_add [Fintype β] (A B : Matrix α β ℂ) :
    actualFrameEuclideanLin (A + B) = actualFrameEuclideanLin A + actualFrameEuclideanLin B := by
  apply LinearMap.ext
  intro x
  simp only [actualFrameEuclideanLin_apply,Matrix.add_mulVec,toLp_add,LinearMap.add_apply]

/-- Literal conjugate-transpose pairing, proved by multiplying actual
one-column matrices; no external adjoint model is used. -/
theorem actualFrameEuclideanLin_conj_inner [Fintype α] [Fintype β]
    (A : Matrix α β ℂ) (x : EuclideanSpace ℂ β) (y : EuclideanSpace ℂ α) :
    inner ℂ (actualFrameEuclideanLin Aᴴ y) x = inner ℂ y (actualFrameEuclideanLin A x) := by
  let U : Matrix β Unit ℂ := fun i _ ↦ ofLp x i
  let V : Matrix α Unit ℂ := fun i _ ↦ ofLp y i
  have h₁ := inner_matrix_col_col (Aᴴ * V) U () ()
  have h₂ := inner_matrix_col_col V (A * U) () ()
  change inner ℂ (toLp 2 (Aᴴ *ᵥ ofLp y)) (toLp 2 (ofLp x)) = ((Aᴴ * V)ᴴ * U) () () at h₁
  change inner ℂ (toLp 2 (ofLp y)) (toLp 2 (A *ᵥ ofLp x)) = (Vᴴ * (A * U)) () () at h₂
  rw [toLp_ofLp] at h₁ h₂
  rw [actualFrameEuclideanLin_apply,actualFrameEuclideanLin_apply,h₁,h₂,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ

abbrev ActualRowKernel (A : Z) : Submodule ℂ (EuclideanSpace ℂ κ) :=
  (actualFrameEuclideanLin A.val).ker

abbrev ActualRowComplementIndex (ι κ : Type*) [Fintype ι] [Fintype κ] :=
  Fin (Fintype.card κ - Fintype.card ι)

theorem actualRowEuclideanAdjoint_rightInverse (A : Z) :
    RightInverse (actualFrameEuclideanLin A.valᴴ) (actualFrameEuclideanLin A.val) := by
  intro x
  rw [← LinearMap.comp_apply,← actualFrameEuclideanLin_mul,A.property,actualFrameEuclideanLin_one,
    LinearMap.id_apply]

/-- The complement is exactly the orthogonal complement of the genuine
image of Aᴴ in the standard Euclidean coordinate space. -/
theorem actualRowKernel_eq_orthogonal (A : Z) :
    ActualRowKernel A = (actualFrameEuclideanLin A.valᴴ).rangeᗮ := by
  ext x
  constructor
  · intro hx
    change actualFrameEuclideanLin A.val x = 0 at hx
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨y,rfl⟩
    rw [actualFrameEuclideanLin_conj_inner,hx,inner_zero_right]
  · intro hx
    rw [Submodule.mem_orthogonal] at hx
    have hz := hx (actualFrameEuclideanLin A.valᴴ (actualFrameEuclideanLin A.val x))
      ⟨actualFrameEuclideanLin A.val x,rfl⟩
    rw [actualFrameEuclideanLin_conj_inner] at hz
    exact inner_self_eq_zero.mp hz

theorem actualRowEuclideanAdjoint_inner (A : Z) (x y : EuclideanSpace ℂ ι) :
    inner ℂ (actualFrameEuclideanLin A.valᴴ x) (actualFrameEuclideanLin A.valᴴ y) = inner ℂ x y := by
  rw [actualFrameEuclideanLin_conj_inner,actualRowEuclideanAdjoint_rightInverse A y]

/-- Rank-nullity applied to the actual surjection proved by the
matrix right inverse, not a postulated rank of A. -/
theorem actualRowKernel_finrank (A : Z) :
    Module.finrank ℂ (ActualRowKernel A) = Fintype.card κ - Fintype.card ι := by
  have h := (actualFrameEuclideanLin A.val).finrank_range_add_finrank_ker
  have hR : (actualFrameEuclideanLin A.val).range = ⊤ :=
    LinearMap.range_eq_top.mpr (actualRowEuclideanAdjoint_rightInverse A).surjective
  rw [hR,finrank_top,finrank_euclideanSpace,finrank_euclideanSpace] at h
  exact Nat.eq_sub_of_add_eq (by simpa only [Nat.add_comm] using h)

def actualRowComplementBasis (A : Z) :
    OrthonormalBasis (ActualRowComplementIndex ι κ) ℂ (ActualRowKernel A) :=
  (stdOrthonormalBasis ℂ (ActualRowKernel A)).reindex (finCongr (actualRowKernel_finrank A))

/-- Genuine orthonormal complement columns chosen from the actual
finite-dimensional kernel; the matrix is the inverse standard
Euclidean matrix presentation of that isometric inclusion. -/
def actualRowComplementColumns (A : Z) : Matrix κ (ActualRowComplementIndex ι κ) ℂ :=
  actualFrameEuclideanMatrix
    ((ActualRowKernel A).subtype.comp (actualRowComplementBasis A).repr.symm.toLinearEquiv.toLinearMap)

theorem actualRowComplementColumns_apply (A : Z) (u : EuclideanSpace ℂ (ActualRowComplementIndex ι κ)) :
    actualFrameEuclideanLin (actualRowComplementColumns A) u =
      ((actualRowComplementBasis A).repr.symm u).val := by
  rw [actualRowComplementColumns,actualFrameEuclideanLin_matrix]
  rfl

theorem actualRowComplementColumns_inner (A : Z) (u v : EuclideanSpace ℂ (ActualRowComplementIndex ι κ)) :
    inner ℂ (actualFrameEuclideanLin (actualRowComplementColumns A) u)
      (actualFrameEuclideanLin (actualRowComplementColumns A) v) = inner ℂ u v := by
  let F := actualFrameEuclideanLin (actualRowComplementColumns A)
  have hF (x : EuclideanSpace ℂ (ActualRowComplementIndex ι κ)) : ‖F x‖ = ‖x‖ := by
    change ‖actualFrameEuclideanLin (actualRowComplementColumns A) x‖ = ‖x‖
    rw [actualRowComplementColumns_apply]
    exact (actualRowComplementBasis A).repr.symm.norm_map x
  exact (LinearMap.norm_map_iff_inner_map_map F).mp hF u v

theorem actualRowComplementColumns_annihilated (A : Z) :
    A.val * actualRowComplementColumns A = 0 := by
  apply actualFrameEuclideanLin_injective
  rw [actualFrameEuclideanLin_mul,actualFrameEuclideanLin_zero]
  apply LinearMap.ext
  intro u
  rw [LinearMap.comp_apply,actualRowComplementColumns_apply]
  exact ((actualRowComplementBasis A).repr.symm u).property

theorem actualRowComplementColumns_isometric (A : Z) :
    (actualRowComplementColumns A)ᴴ * actualRowComplementColumns A = 1 := by
  apply actualFrameEuclideanLin_injective
  rw [actualFrameEuclideanLin_mul,actualFrameEuclideanLin_one]
  apply LinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [LinearMap.comp_apply,actualFrameEuclideanLin_conj_inner,LinearMap.id_apply]
  exact actualRowComplementColumns_inner A u v

/-- Actual resolution of the identity, not just a dimension match:
the complement projection plus the original projector is 1. -/
theorem actualRowComplementColumns_resolution [DecidableEq κ] (A : Z) :
    actualRowComplementColumns A * (actualRowComplementColumns A)ᴴ + A.valᴴ * A.val = 1 := by
  let J := actualRowComplementColumns A
  have hAJ : A.val * J = 0 := actualRowComplementColumns_annihilated A
  have hJA : Jᴴ * A.valᴴ = 0 := by
    have h := congrArg Matrix.conjTranspose hAJ
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_zero] using h
  have hJ₁ (u : EuclideanSpace ℂ (ActualRowComplementIndex ι κ)) :
      actualFrameEuclideanLin Jᴴ (actualFrameEuclideanLin J u) = u := by
    rw [← LinearMap.comp_apply,← actualFrameEuclideanLin_mul,
      show Jᴴ * J = 1 from actualRowComplementColumns_isometric A,
      actualFrameEuclideanLin_one,LinearMap.id_apply]
  have hJ₂ (y : EuclideanSpace ℂ ι) :
      actualFrameEuclideanLin Jᴴ (actualFrameEuclideanLin A.valᴴ y) = 0 := by
    rw [← LinearMap.comp_apply,← actualFrameEuclideanLin_mul,hJA,actualFrameEuclideanLin_zero,
      LinearMap.zero_apply]
  apply actualFrameEuclideanLin_injective
  rw [actualFrameEuclideanLin_add,actualFrameEuclideanLin_mul,actualFrameEuclideanLin_mul,
    actualFrameEuclideanLin_one]
  apply LinearMap.ext
  intro x
  let y := actualFrameEuclideanLin A.val x
  let z := x - actualFrameEuclideanLin A.valᴴ y
  have hz : actualFrameEuclideanLin A.val z = 0 := by
    change actualFrameEuclideanLin A.val (x - actualFrameEuclideanLin A.valᴴ y) = 0
    rw [map_sub,actualRowEuclideanAdjoint_rightInverse A y,sub_self]
  let u := (actualRowComplementBasis A).repr (⟨z,hz⟩ : ActualRowKernel A)
  have hu : actualFrameEuclideanLin J u = z := by
    change actualFrameEuclideanLin (actualRowComplementColumns A) u = z
    rw [actualRowComplementColumns_apply]
    exact congrArg Subtype.val ((actualRowComplementBasis A).repr.symm_apply_apply ⟨z,hz⟩)
  have hx : x = actualFrameEuclideanLin J u + actualFrameEuclideanLin A.valᴴ y :=
    (sub_add_cancel x (actualFrameEuclideanLin A.valᴴ y)).symm.trans
      (congrArg (fun w ↦ w + actualFrameEuclideanLin A.valᴴ y) hu.symm)
  have hJx : actualFrameEuclideanLin Jᴴ x = u := by
    rw [hx,map_add,hJ₁,hJ₂,add_zero]
  change actualFrameEuclideanLin J (actualFrameEuclideanLin Jᴴ x) + actualFrameEuclideanLin A.valᴴ y = x
  rw [hJx,← hx]

#print axioms actualFrameEuclideanLin_conj_inner
#print axioms actualRowEuclideanAdjoint_rightInverse
#print axioms actualRowKernel_eq_orthogonal
#print axioms actualRowKernel_finrank
#print axioms actualRowComplementColumns_annihilated
#print axioms actualRowComplementColumns_isometric
#print axioms actualRowComplementColumns_resolution
end CannasHarness.Smooth.HW20ActualRowComplement
