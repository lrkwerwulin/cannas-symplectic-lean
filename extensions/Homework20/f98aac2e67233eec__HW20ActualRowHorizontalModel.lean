import CannasHarness.HW20ActualRowComplement
import CannasHarness.HW20ActualRowTransverse
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A common fixed matrix model for the actual native horizontal
tangents in HW20(1). The forward map is the intrinsic inclusion
followed by multiplying with the actual orthonormal complement,
and the inverse in ambient matrices is multiplication by Jᴴ. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

noncomputable section

open Function
open scoped Matrix Matrix.Norms.Elementwise

namespace CannasHarness.Smooth.HW20ActualRowHorizontalModel

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowIntrinsic
open CannasHarness.Smooth.HW20ActualRowTransverse
open CannasHarness.Smooth.HW20ActualRowComplement

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "R" => Matrix ι κ ℂ
local notation "S" => Matrix ι ι ℂ
local notation "D" => ActualRowComplementIndex ι κ
local notation "W" => Matrix ι D ℂ

/-- The genuine complex matrix subspace of horizontal variations
BAᴴ=0, not a putative abstract tangent space of a quotient. -/
def actualRowHorizontalComplexSubmodule (A : Z) : Submodule ℂ R :=
  ({ toFun := fun B ↦ B * A.valᴴ
     map_add' := fun B C ↦ Matrix.add_mul B C A.valᴴ
     map_smul' := fun z B ↦ Matrix.smul_mul z B A.valᴴ } : R →ₗ[ℂ] S).ker

omit [Fintype ι] in
theorem actualRowHorizontalComplexSubmodule_mem (A : Z) (B : R) :
    B ∈ actualRowHorizontalComplexSubmodule A ↔ B * A.valᴴ = 0 := Iff.rfl

abbrev ActualRowHorizontalComplex (A : Z) := ↥(actualRowHorizontalComplexSubmodule A)

abbrev ActualRowHorizontalReal (A : Z) := ↥((actualRowHorizontalComplexSubmodule A).restrictScalars ℝ)

/-- Explicit complex coordinates B↦BJ, with inverse C↦CJᴴ. -/
def actualRowHorizontalComplexEquiv (A : Z) : ActualRowHorizontalComplex A ≃ₗ[ℂ] W := by
  classical
  let J := actualRowComplementColumns A
  have hAJ : A.val * J = 0 := actualRowComplementColumns_annihilated A
  have hJA : Jᴴ * A.valᴴ = 0 := by
    have h := congrArg Matrix.conjTranspose hAJ
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_zero] using h
  refine
    { toFun := fun B ↦ B.val * J
      invFun := fun C ↦ ⟨C * Jᴴ,?_⟩
      map_add' := fun B C ↦ Matrix.add_mul B.val C.val J
      map_smul' := fun z B ↦ Matrix.smul_mul z B.val J
      left_inv := ?_
      right_inv := ?_ }
  · change (C * Jᴴ) * A.valᴴ = 0
    rw [Matrix.mul_assoc,hJA,Matrix.mul_zero]
  · intro B
    apply Subtype.ext
    change (B.val * J) * Jᴴ = B.val
    have hB : B.val * A.valᴴ = 0 := B.property
    calc
      (B.val * J) * Jᴴ = B.val * (J * Jᴴ) := Matrix.mul_assoc _ _ _
      _ = B.val * (J * Jᴴ + A.valᴴ * A.val) := by
        rw [Matrix.mul_add,← Matrix.mul_assoc B.val A.valᴴ A.val,hB,Matrix.zero_mul,add_zero]
      _ = B.val := by
        rw [show J * Jᴴ + A.valᴴ * A.val = 1 from actualRowComplementColumns_resolution A,
          Matrix.mul_one]
  · intro C
    change (C * Jᴴ) * J = C
    rw [Matrix.mul_assoc,show Jᴴ * J = 1 from actualRowComplementColumns_isometric A,Matrix.mul_one]

theorem actualRowHorizontalComplexEquiv_apply (A : Z) (B : ActualRowHorizontalComplex A) :
    actualRowHorizontalComplexEquiv A B = B.val * actualRowComplementColumns A := rfl

theorem actualRowHorizontalComplexEquiv_symm_apply (A : Z) (C : W) :
    ((actualRowHorizontalComplexEquiv A).symm C).val = C * (actualRowComplementColumns A)ᴴ := rfl

theorem actualRowHorizontalComplex_finrank (A : Z) :
    Module.finrank ℂ (ActualRowHorizontalComplex A) =
      Fintype.card ι * (Fintype.card κ - Fintype.card ι) := by
  rw [(actualRowHorizontalComplexEquiv A).finrank_eq]
  simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]

/-- Matrix image of the original native horizontal tangent, not an
abstractly chosen real identification with the matrix subspace. -/
def actualNativeRowHorizontalMatrix (A : Z) :
    ActualRowHorizontal A →L[ℝ] ActualRowHorizontalReal A :=
  ((actualRowInclusionDifferential A).comp (actualRowOrbitRetraction A).ker.subtypeL).codRestrict
    ((actualRowHorizontalComplexSubmodule A).restrictScalars ℝ)
      (fun x ↦ actualRowHorizontal_matrix A x)

theorem actualNativeRowHorizontalMatrix_val (A : Z) (v : ActualRowHorizontal A) :
    (actualNativeRowHorizontalMatrix A v).val = actualRowInclusionDifferential A v.val := rfl

/-- Surjectivity uses the full literal native Gram kernel and the
proved gauge-retraction criterion. -/
theorem actualNativeRowHorizontalMatrix_bijective (A : Z) :
    Bijective (actualNativeRowHorizontalMatrix A) := by
  constructor
  · intro v w h
    apply Subtype.ext
    exact actualRowInclusionDifferential_injective A (congrArg Subtype.val h)
  · intro C
    let B := C.val
    have hBA : B * A.valᴴ = 0 := C.property
    have hAB : A.val * Bᴴ = 0 := by
      have h := congrArg Matrix.conjTranspose hBA
      simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_zero]
        using h
    have hRange : B ∈ (actualRowInclusionDifferential A).range :=
      (actualRowInclusionDifferential_range_iff A B).mpr (by rw [hAB,hBA,zero_add])
    obtain ⟨v,hv⟩ := hRange
    have hv' : actualRowInclusionDifferential A v = B := hv
    have h0 : actualRowOrbitRetraction A v = 0 :=
      (actualRowOrbitRetraction_zero_iff A v).mpr
        ((congrArg (fun X : R ↦ X * A.valᴴ) hv').trans hBA)
    exact ⟨⟨v,h0⟩,Subtype.ext hv⟩

/-- Common real continuous-linear model of the actual native
horizontal space for any frame center, with same finite cardinals. -/
def actualNativeRowHorizontalEquiv (A : Z) : ActualRowHorizontal A ≃L[ℝ] W := by
  let e := LinearEquiv.ofBijective (actualNativeRowHorizontalMatrix A).toLinearMap
    (actualNativeRowHorizontalMatrix_bijective A)
  exact (e.trans ((actualRowHorizontalComplexEquiv A).restrictScalars ℝ)).toContinuousLinearEquiv

theorem actualNativeRowHorizontalEquiv_apply (A : Z) (v : ActualRowHorizontal A) :
    actualNativeRowHorizontalEquiv A v =
      actualRowInclusionDifferential A v.val * actualRowComplementColumns A := rfl

theorem actualNativeRowHorizontalEquiv_symm_matrix (A : Z) (C : W) :
    actualRowInclusionDifferential A ((actualNativeRowHorizontalEquiv A).symm C).val =
      C * (actualRowComplementColumns A)ᴴ := by
  let E := LinearEquiv.ofBijective (actualNativeRowHorizontalMatrix A).toLinearMap
    (actualNativeRowHorizontalMatrix_bijective A)
  let L := (actualRowHorizontalComplexEquiv A).restrictScalars ℝ
  have h : actualNativeRowHorizontalMatrix A ((actualNativeRowHorizontalEquiv A).symm C) =
      (actualRowHorizontalComplexEquiv A).symm C := by
    change E (E.symm (L.symm C)) = L.symm C
    exact E.apply_symm_apply _
  exact (congrArg Subtype.val h).trans (actualRowHorizontalComplexEquiv_symm_apply A C)

#print axioms actualRowHorizontalComplexEquiv_apply
#print axioms actualRowHorizontalComplexEquiv_symm_apply
#print axioms actualRowHorizontalComplex_finrank
#print axioms actualNativeRowHorizontalMatrix_bijective
#print axioms actualNativeRowHorizontalEquiv_apply
#print axioms actualNativeRowHorizontalEquiv_symm_matrix
end CannasHarness.Smooth.HW20ActualRowHorizontalModel
