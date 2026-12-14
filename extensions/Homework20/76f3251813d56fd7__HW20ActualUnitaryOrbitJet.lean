import CannasHarness.HW20ActualUnitaryTangent
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-! HW20(1): true intrinsic differential of the actual unitary orbit
map at the identity, and its image in the original row level. The
kernel of the differentiated actual projector is proved to be the orbit
directions on this same native tangent, without introducing a quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

noncomputable section
open Function Set
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualUnitaryOrbitJet

open CannasHarness.Smooth.HW20ActualRowGram
open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualRowIntrinsic
open CannasHarness.Smooth.HW20ActualUnitaryRows
open CannasHarness.Smooth.HW20ActualUnitaryTangent

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "G" => (Matrix.unitaryGroup ι ℂ)
local notation "Z" => ActualRowZero ι κ
local notation "S" => Matrix ι ι ℂ
local notation "R" => Matrix ι κ ℂ
local notation "Q" => Matrix κ κ ℂ
local notation "N" => ActualRowFixedModel ι ι
local notation "M" => ActualRowFixedModel ι κ
local notation "IN" => (𝓘(ℝ,N))
local notation "IM" => (𝓘(ℝ,M))
local notation "IS" => (𝓘(ℝ,S))
local notation "IR" => (𝓘(ℝ,R))
local notation "IQ" => (𝓘(ℝ,Q))

local instance unitaryCharted : ChartedSpace N G := actualUnitaryGramChartedSpace ι
local instance rectRowCharted : ChartedSpace M Z := actualRowLevelChartedSpace ι κ

theorem actualUnitaryOrbit_smooth (A : Z) :
    ContMDiff IN IM ∞ (fun u : G ↦ actualUnitaryRowMultiply u A) :=
  actualUnitaryRowMultiply_smooth.comp (contMDiff_id.prodMk (contMDiff_const (c := A)))

theorem actualUnitaryOrbit_one (A : Z) : actualUnitaryRowMultiply (1 : G) A = A := by
  apply Subtype.ext
  exact Matrix.one_mul A.val

/-- Genuine native derivative on the stock unitary and row spaces. -/
def actualUnitaryOrbitDerivative (A : Z) : N →L[ℝ] M :=
  mfderiv IN IM (fun u : G ↦ actualUnitaryRowMultiply u A) (1 : G)

omit [DecidableEq ι] in
def actualRightMultiplyRow (A : R) : S →L[ℝ] R := by
  letI : FiniteDimensional ℝ S := by
    change FiniteDimensional ℝ (ι → ι → ℂ)
    infer_instance
  exact ({ toFun := fun X ↦ X * A
           map_add' := fun X Y ↦ Matrix.add_mul X Y A
           map_smul' := fun a X ↦ Matrix.smul_mul a X A } : S →ₗ[ℝ] R).toContinuousLinearMap

omit [Fintype κ] [DecidableEq ι] in
theorem actualRightMultiplyRow_apply (A : R) (X : S) :
    actualRightMultiplyRow A X = X * A := rfl

/-- The manifold chain rule computes the composition of the intrinsic
jet and the literal matrix inclusion. It is not an ambient substitute
for the intrinsic differential. -/
theorem actualUnitaryOrbitDerivative_ambient (A : Z) :
    (actualRowInclusionDifferential A).comp (actualUnitaryOrbitDerivative A) =
      (actualRightMultiplyRow A.val).comp (actualUnitaryMatrixDifferential (1 : G)) := by
  let f : G → Z := fun u ↦ actualUnitaryRowMultiply u A
  have h₀ : f 1 = A := actualUnitaryOrbit_one A
  have h₁ : HasMFDerivAt IN IM f (1 : G) (actualUnitaryOrbitDerivative A) :=
    ((actualUnitaryOrbit_smooth A).mdifferentiableAt (by simp)).hasMFDerivAt
  have h₂ : HasMFDerivAt IM IR (Subtype.val : Z → R) (f 1) (actualRowInclusionDifferential A) := by
    rw [h₀,actualRowInclusionDifferential_eq]
    exact actualRowInclusion_hasMFDerivAt A
  have h₃ : HasMFDerivAt IN IS (Subtype.val : G → S) (1 : G)
      (actualUnitaryMatrixDifferential (1 : G)) :=
    (actualUnitaryMatrix_inclusion_smooth.mdifferentiableAt (by simp)).hasMFDerivAt
  have h₄ : HasMFDerivAt IS IR (actualRightMultiplyRow A.val) ((1 : G).val)
      (actualRightMultiplyRow A.val) :=
    (actualRightMultiplyRow A.val).hasFDerivAt.hasMFDerivAt
  exact (h₂.comp (1 : G) h₁).mfderiv.symm.trans (h₄.comp (1 : G) h₃).mfderiv

theorem actualUnitaryOrbitDerivative_coordinate (A : Z) (u : N) :
    actualRowInclusionDifferential A (actualUnitaryOrbitDerivative A u) =
      (actualUnitaryIdentitySkewEquiv ι u).val * A.val := by
  rw [actualUnitaryIdentitySkewEquiv_val,← actualRightMultiplyRow_apply]
  exact congrArg (fun L : N →L[ℝ] R ↦ L u) (actualUnitaryOrbitDerivative_ambient A)

theorem actualUnitaryOrbitDerivative_injective (A : Z) :
    Injective (actualUnitaryOrbitDerivative A) := by
  intro u v h
  have h' := congrArg (actualRowInclusionDifferential A) h
  rw [actualUnitaryOrbitDerivative_coordinate,actualUnitaryOrbitDerivative_coordinate] at h'
  have h'' := congrArg (fun B : R ↦ B * A.valᴴ) h'
  simp only [Matrix.mul_assoc,A.property,Matrix.mul_one] at h''
  exact (actualUnitaryIdentitySkewEquiv ι).injective (Subtype.ext h'')

/-- Every actual infinitesimal orbit direction, and only such a
direction, is X A for a genuine skew-adjoint X. -/
theorem actualUnitaryOrbitDerivative_ambient_range_iff (A : Z) (B : R) :
    B ∈ ((actualRowInclusionDifferential A).comp (actualUnitaryOrbitDerivative A)).range ↔
      ∃ X : ActualUnitarySkew ι, B = X.val * A.val := by
  change (∃ u : N, actualRowInclusionDifferential A (actualUnitaryOrbitDerivative A u) = B) ↔ _
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨actualUnitaryIdentitySkewEquiv ι u,hu.symm.trans (actualUnitaryOrbitDerivative_coordinate A u)⟩
  · rintro ⟨X,rfl⟩
    let E := actualUnitaryIdentitySkewEquiv ι
    refine ⟨E.symm X,?_⟩
    rw [actualUnitaryOrbitDerivative_coordinate]
    exact congrArg (fun Y : ActualUnitarySkew ι ↦ Y.val * A.val) (E.apply_symm_apply X)

omit [DecidableEq ι] in
/-- Differentiate the literal AᴴA matrix (the historical orbit invariant),
not the quotient map of a newly postulated smooth Grassmannian. -/
def actualRowProjectorAmbientJet (A : R) : R →L[ℝ] Q :=
  (rowProduct (ι := κ) (κ := ι)).precompR R (rowAdjoint A) (ContinuousLinearMap.id ℝ R) +
    (rowProduct (ι := κ) (κ := ι)).precompL R rowAdjoint A

omit [DecidableEq ι] in
theorem actualRowProjectorAmbientJet_apply (A B : R) :
    actualRowProjectorAmbientJet A B = Aᴴ * B + Bᴴ * A := rfl

omit [DecidableEq ι] in
theorem actualRowProjector_hasFDerivAt (A : R) :
    HasFDerivAt (fun B : R ↦ Bᴴ * B) (actualRowProjectorAmbientJet A) A :=
  (rowProduct (ι := κ) (κ := ι)).hasFDerivAt_of_bilinear rowAdjoint.hasFDerivAt
    (hasFDerivAt_id A)

def actualRowProjectorDifferential (A : Z) : M →L[ℝ] Q :=
  mfderiv IM IQ (fun B : Z ↦ B.valᴴ * B.val) A

theorem actualRowProjectorDifferential_eq (A : Z) :
    actualRowProjectorDifferential A =
      (actualRowProjectorAmbientJet A.val).comp (actualRowInclusionDifferential A) := by
  rw [actualRowInclusionDifferential_eq]
  exact ((actualRowProjector_hasFDerivAt A.val).hasMFDerivAt.comp A
    (actualRowInclusion_hasMFDerivAt A)).mfderiv

/-- On the true Gram tangent, the literal projector jet vanishes exactly
on the image of the native orbit jet. No differential on a quotient
manifold is asserted. -/
theorem actualRowProjectorDifferential_ker (A : Z) :
    (actualRowProjectorDifferential A).ker = (actualUnitaryOrbitDerivative A).range := by
  ext v
  let B := actualRowInclusionDifferential A v
  have hB : A.val * Bᴴ + B * A.valᴴ = 0 :=
    (actualRowInclusionDifferential_range_iff A B).mp ⟨v,rfl⟩
  have hProj : actualRowProjectorDifferential A v = A.valᴴ * B + Bᴴ * A.val := by
    rw [actualRowProjectorDifferential_eq,ContinuousLinearMap.comp_apply,
      actualRowProjectorAmbientJet_apply]
  change (actualRowProjectorDifferential A v = 0) ↔
    ∃ u : N, actualUnitaryOrbitDerivative A u = v
  rw [hProj]
  constructor
  · intro h
    have hK : (B * A.valᴴ)ᴴ = -(B * A.valᴴ) := by
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
      exact add_eq_zero_iff_eq_neg.mp hB
    have hm := congrArg (fun T : Q ↦ A.val * T) h
    have hm' : B + (A.val * Bᴴ) * A.val = 0 := by
      rw [Matrix.mul_add,← Matrix.mul_assoc A.val A.valᴴ,A.property,Matrix.one_mul,
        ← Matrix.mul_assoc A.val Bᴴ,Matrix.mul_zero] at hm
      exact hm
    have hBA : B = (B * A.valᴴ) * A.val := by
      rw [add_eq_zero_iff_eq_neg,show A.val * Bᴴ = -(B * A.valᴴ)
        from add_eq_zero_iff_eq_neg.mp hB,Matrix.neg_mul,neg_neg] at hm'
      exact hm'
    let X : ActualUnitarySkew ι := ⟨B * A.valᴴ,hK⟩
    obtain ⟨u,hu⟩ := (actualUnitaryIdentitySkewEquiv ι).surjective X
    refine ⟨u,(actualRowInclusionDifferential_injective A) ?_⟩
    rw [actualUnitaryOrbitDerivative_coordinate,hu]
    exact hBA.symm
  · rintro ⟨u,rfl⟩
    let X := actualUnitaryIdentitySkewEquiv ι u
    have hs : X.valᴴ = -X.val := X.property
    change A.valᴴ * (actualRowInclusionDifferential A (actualUnitaryOrbitDerivative A u)) +
      (actualRowInclusionDifferential A (actualUnitaryOrbitDerivative A u))ᴴ * A.val = 0
    rw [actualUnitaryOrbitDerivative_coordinate]
    change A.valᴴ * (X.val * A.val) + (X.val * A.val)ᴴ * A.val = 0
    rw [Matrix.conjTranspose_mul,hs,Matrix.mul_assoc,Matrix.neg_mul,
      Matrix.mul_neg,add_neg_cancel]

#print axioms actualUnitaryOrbitDerivative_ambient
#print axioms actualUnitaryOrbitDerivative_coordinate
#print axioms actualUnitaryOrbitDerivative_injective
#print axioms actualUnitaryOrbitDerivative_ambient_range_iff
#print axioms actualRowProjector_hasFDerivAt
#print axioms actualRowProjectorDifferential_eq
#print axioms actualRowProjectorDifferential_ker
end CannasHarness.Smooth.HW20ActualUnitaryOrbitJet
