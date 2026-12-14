import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.Star.Module

/-! Cannas HW20(1), p.168, with the literal rectangular row level AAᴴ=1.
Its real Hermitian-valued Gram map has an actual split derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000

noncomputable section
open Function
open scoped Matrix Matrix.Norms.Elementwise ContDiff

namespace CannasHarness.Smooth.HW20ActualRowGram

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "R" => Matrix ι κ ℂ
local notation "C" => Matrix κ ι ℂ
local notation "S" => Matrix ι ι ℂ
local notation "H" => (selfAdjoint S : Type _)

private theorem matrixRealFinite (α β : Type*) [Fintype α] [Fintype β] :
    FiniteDimensional ℝ (Matrix α β ℂ) := by
  change FiniteDimensional ℝ (α → β → ℂ)
  infer_instance

attribute [local instance] matrixRealFinite

local instance : NormedAddCommGroup H :=
  (selfAdjoint.submodule ℝ S).normedAddCommGroup

local instance : NormedSpace ℝ H :=
  inferInstanceAs (NormedSpace ℝ ↥(selfAdjoint.submodule ℝ S))

local instance : FiniteDimensional ℝ H :=
  inferInstanceAs (FiniteDimensional ℝ ↥(selfAdjoint.submodule ℝ S))

/-- Real continuous linear adjoint of a rectangular array. -/
def rowAdjoint : R →L[ℝ] C :=
  ({ toFun := Matrix.conjTranspose
     map_add' := Matrix.conjTranspose_add
     map_smul' := by
       intro r B
       change (r • B)ᴴ = r • Bᴴ
       rw [Matrix.conjTranspose_smul,star_trivial] } : R →ₗ[ℝ] C).toContinuousLinearMap

/-- The bilinear map is the ordinary rectangular product of two actual matrices. -/
def rowProduct : R →L[ℝ] C →L[ℝ] S := by
  let L (A : R) : C →ₗ[ℝ] S :=
    { toFun := fun B ↦ A * B
      map_add' := Matrix.mul_add A
      map_smul' := fun r B ↦ Matrix.mul_smul A r B }
  let B : R →ₗ[ℝ] (C →L[ℝ] S) :=
    { toFun := fun A ↦ (L A).toContinuousLinearMap
      map_add' := by
        intro A A'
        apply ContinuousLinearMap.ext
        intro X
        exact Matrix.add_mul A A' X
      map_smul' := by
        intro r A
        apply ContinuousLinearMap.ext
        intro X
        exact Matrix.smul_mul r A X }
  exact B.toContinuousLinearMap

def rowHermitianPart : S →L[ℝ] H :=
  (selfAdjointPart ℝ : S →ₗ[ℝ] H).toContinuousLinearMap

/-- The target is the actual Hermitian subspace of square complex matrices. -/
def actualRowGram (A : R) : H :=
  rowHermitianPart (rowProduct A (rowAdjoint A))

theorem actualRowGram_coe (A : R) : (actualRowGram A : S) = A * Aᴴ := by
  have h : IsSelfAdjoint (A * Aᴴ) := by
    change (A * Aᴴ)ᴴ = A * Aᴴ
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  exact h.coe_selfAdjointPart_apply ℝ

/-- Real Fréchet derivative, with both terms differentiated before projection. -/
def actualRowGramDerivative (A : R) : R →L[ℝ] H :=
  rowHermitianPart.comp
    (rowProduct.precompR R A rowAdjoint +
      rowProduct.precompL R (ContinuousLinearMap.id ℝ R) (rowAdjoint A))

theorem actualRowGram_hasFDerivAt (A : R) :
    HasFDerivAt actualRowGram (actualRowGramDerivative A) A :=
  rowHermitianPart.hasFDerivAt.comp A
    (rowProduct.hasFDerivAt_of_bilinear (hasFDerivAt_id A) rowAdjoint.hasFDerivAt)

theorem actualRowGramDerivative_coe (A B : R) :
    (actualRowGramDerivative A B : S) = A * Bᴴ + B * Aᴴ := by
  have h : IsSelfAdjoint (A * Bᴴ + B * Aᴴ) := by
    change (A * Bᴴ + B * Aᴴ)ᴴ = A * Bᴴ + B * Aᴴ
    rw [Matrix.conjTranspose_add,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_conjTranspose,add_comm]
  exact h.coe_selfAdjointPart_apply ℝ

theorem actualRowGram_contDiff : ContDiff ℝ ∞ (actualRowGram (ι := ι) (κ := κ)) := by
  have hmul : ContDiff ℝ ∞ (fun ab : R × C ↦ rowProduct ab.1 ab.2) :=
    (rowProduct (ι := ι) (κ := κ)).isBoundedBilinearMap.contDiff
  have hpair : ContDiff ℝ ∞ (fun A : R ↦ (A,rowAdjoint A)) :=
    (contDiff_id : ContDiff ℝ ∞ (id : R → R)).prodMk
      (rowAdjoint (ι := ι) (κ := κ)).contDiff
  exact (rowHermitianPart (ι := ι)).contDiff.comp (hmul.comp hpair)

/-- Prescribe an actual real Hermitian variation by returning half its product
with the chosen row frame. No transpose condition is supplied on the input. -/
def actualRowGramRightSplit (A : R) : H →L[ℝ] R := by
  let L : H →ₗ[ℝ] R :=
    { toFun := fun B ↦ (B : S) * A
      map_add' := fun B B' ↦ Matrix.add_mul (B : S) (B' : S) A
      map_smul' := fun r B ↦ Matrix.smul_mul r (B : S) A }
  exact (1 / 2 : ℝ) • L.toContinuousLinearMap

omit [Fintype κ] in
theorem actualRowGramRightSplit_apply (A : R) (B : H) :
    actualRowGramRightSplit A B = (1 / 2 : ℝ) • ((B : S) * A) :=
  rfl

variable [DecidableEq ι]

/-- At the printed level the true derivative is split onto its full Hermitian
target, including all real diagonal and off-diagonal variations. -/
theorem actualRowGramDerivative_rightInverse (A : R) (hA : A * Aᴴ = (1 : S)) :
    RightInverse (actualRowGramRightSplit A) (actualRowGramDerivative A) := by
  intro B
  apply Subtype.ext
  have hB : (B : S)ᴴ = (B : S) := B.property
  rw [actualRowGramDerivative_coe,actualRowGramRightSplit_apply,Matrix.conjTranspose_smul,
    star_trivial,Matrix.conjTranspose_mul,hB,Matrix.mul_smul,Matrix.smul_mul,
    ← Matrix.mul_assoc A Aᴴ (B : S),hA,one_mul,Matrix.mul_assoc (B : S) A Aᴴ,hA,mul_one,
    ← add_smul]
  norm_num

theorem actualRowGram_regular (A : R) (hA : A * Aᴴ = (1 : S)) :
    Surjective (fderiv ℝ actualRowGram A) := by
  rw [(actualRowGram_hasFDerivAt A).fderiv]
  exact (actualRowGramDerivative_rightInverse A hA).surjective

#print axioms actualRowGram_coe
#print axioms actualRowGram_hasFDerivAt
#print axioms actualRowGramDerivative_coe
#print axioms actualRowGram_contDiff
#print axioms actualRowGramRightSplit_apply
#print axioms actualRowGramDerivative_rightInverse
#print axioms actualRowGram_regular
end CannasHarness.Smooth.HW20ActualRowGram
