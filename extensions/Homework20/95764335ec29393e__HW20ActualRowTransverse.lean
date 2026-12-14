import CannasHarness.HW20ActualUnitaryOrbitJet
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Star.Module

/-! Projected native transverse complement for HW20(1), on the genuine
rectangular row atlas. The gauge uses the actual skew part of BAᴴ, whose
true linear differential splits the already proved orbital tangent. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 660000

noncomputable section
open Function
open scoped Matrix Matrix.Norms.Elementwise ContDiff Manifold

namespace CannasHarness.Smooth.HW20ActualRowTransverse

open CannasHarness.Smooth.HW20ActualRowGram
open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowIntrinsic
open CannasHarness.Smooth.HW20ActualUnitaryTangent
open CannasHarness.Smooth.HW20ActualUnitaryOrbitJet

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "S" => Matrix ι ι ℂ
local notation "R" => Matrix ι κ ℂ
local notation "N" => ActualRowFixedModel ι ι
local notation "M" => ActualRowFixedModel ι κ

omit [DecidableEq ι] in
theorem actualSkewPart_eq (X : ActualUnitarySkew ι) :
    (skewAdjointPart ℝ X.val : ActualUnitarySkew ι) = X := by
  exact DFunLike.congr_fun (skewAdjointPart_comp_subtype_skewAdjoint (A := S) ℝ) X

/-- The physical ambient linear gauge, in the actual native unitary
coordinates at identity. Its kernel detects vanishing skew part of BAᴴ. -/
def actualRowGauge (A : Z) : R →L[ℝ] N := by
  letI : FiniteDimensional ℝ S := by
    change FiniteDimensional ℝ (ι → ι → ℂ)
    infer_instance
  let D : S →ₗ[ℝ] ActualUnitarySkew ι := skewAdjointPart ℝ
  exact (actualUnitaryIdentitySkewEquiv ι).symm.toContinuousLinearMap.comp
    (D.toContinuousLinearMap.comp ((rowProduct (ι := ι) (κ := κ)).flip A.valᴴ))

theorem actualRowGauge_apply (A : Z) (B : R) :
    actualRowGauge A B =
      (actualUnitaryIdentitySkewEquiv ι).symm (skewAdjointPart ℝ (B * A.valᴴ)) := rfl

theorem actualRowGauge_center (A : Z) : actualRowGauge A A.val = 0 := by
  rw [actualRowGauge_apply,A.property]
  have h : IsSelfAdjoint (1 : S) := by
    change (1 : S)ᴴ = 1
    exact Matrix.conjTranspose_one
  rw [h.skewAdjointPart_apply ℝ,map_zero]

theorem actualRowGauge_zero_iff (A : Z) (B : R) :
    actualRowGauge A B = 0 ↔ (B * A.valᴴ)ᴴ = B * A.valᴴ := by
  let E := actualUnitaryIdentitySkewEquiv ι
  rw [actualRowGauge_apply,← E.symm.map_zero]
  constructor
  · intro h
    have h' := congrArg Subtype.val (E.symm.injective h)
    change (⅟ (2 : ℝ)) • (B * A.valᴴ - star (B * A.valᴴ)) = 0 at h'
    have h'' : B * A.valᴴ - star (B * A.valᴴ) = 0 :=
      (smul_eq_zero.mp h').resolve_left (by simp)
    exact (sub_eq_zero.mp h'').symm
  · intro h
    have hA : IsSelfAdjoint (B * A.valᴴ) := h
    rw [hA.skewAdjointPart_apply ℝ]

/-- Exact derivative of the gauge along a native tangent coordinate. -/
def actualRowOrbitRetraction (A : Z) : M →L[ℝ] N :=
  (actualRowGauge A).comp (actualRowInclusionDifferential A)

theorem actualRowOrbitRetraction_matrix (A : Z) (v : M) :
    (actualUnitaryIdentitySkewEquiv ι (actualRowOrbitRetraction A v)).val =
      actualRowInclusionDifferential A v * A.valᴴ := by
  let B := actualRowInclusionDifferential A v
  let E := actualUnitaryIdentitySkewEquiv ι
  have hB : A.val * Bᴴ + B * A.valᴴ = 0 :=
    (actualRowInclusionDifferential_range_iff A B).mp ⟨v,rfl⟩
  have hX : (B * A.valᴴ)ᴴ = -(B * A.valᴴ) := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    exact add_eq_zero_iff_eq_neg.mp hB
  let X : ActualUnitarySkew ι := ⟨B * A.valᴴ,hX⟩
  change (E (actualRowGauge A B)).val = X.val
  rw [actualRowGauge_apply,show (actualUnitaryIdentitySkewEquiv ι) = E from rfl,
    E.apply_symm_apply]
  exact congrArg Subtype.val (actualSkewPart_eq X)

theorem actualRowOrbitRetraction_rightInverse (A : Z) :
    Function.RightInverse (actualUnitaryOrbitDerivative A) (actualRowOrbitRetraction A) := by
  intro x
  apply (actualUnitaryIdentitySkewEquiv ι).injective
  apply Subtype.ext
  rw [actualRowOrbitRetraction_matrix,actualUnitaryOrbitDerivative_coordinate,
    Matrix.mul_assoc,A.property,Matrix.mul_one]

theorem actualRowOrbitRetraction_zero_iff (A : Z) (v : M) :
    actualRowOrbitRetraction A v = 0 ↔ actualRowInclusionDifferential A v * A.valᴴ = 0 := by
  let E := actualUnitaryIdentitySkewEquiv ι
  rw [← actualRowOrbitRetraction_matrix,← show (E 0).val = 0 from by rw [map_zero]; rfl]
  exact ⟨fun h ↦ congrArg (fun u ↦ (E u).val) h,
    fun h ↦ E.injective (Subtype.ext h)⟩

/-- Genuine horizontal complement in native row tangent coordinates. -/
abbrev ActualRowHorizontal (A : Z) := ↥((actualRowOrbitRetraction A).ker)

def actualRowHorizontalProjection (A : Z) : M →L[ℝ] ActualRowHorizontal A := by
  let D := actualRowOrbitRetraction A
  let V := actualUnitaryOrbitDerivative A
  have h (v : M) : (ContinuousLinearMap.id ℝ M - V.comp D) v ∈ D.ker := by
    change D (v - V (D v)) = 0
    rw [map_sub,actualRowOrbitRetraction_rightInverse A (D v),sub_self]
  exact (ContinuousLinearMap.id ℝ M - V.comp D).codRestrict D.ker h

theorem actualRowHorizontalProjection_val (A : Z) (v : M) :
    (actualRowHorizontalProjection A v).val =
      v - actualUnitaryOrbitDerivative A (actualRowOrbitRetraction A v) := rfl

/-- Orthogonal projector of the original complex row span, acting here on
the right of the actual ambient tangent matrix. -/
theorem actualRowHorizontalProjection_matrix (A : Z) (v : M) :
    actualRowInclusionDifferential A (actualRowHorizontalProjection A v).val =
      actualRowInclusionDifferential A v - actualRowInclusionDifferential A v * (A.valᴴ * A.val) := by
  rw [actualRowHorizontalProjection_val,map_sub,actualUnitaryOrbitDerivative_coordinate,
    actualRowOrbitRetraction_matrix,Matrix.mul_assoc]

theorem actualRowHorizontal_matrix (A : Z) (v : ActualRowHorizontal A) :
    actualRowInclusionDifferential A v.val * A.valᴴ = 0 :=
  (actualRowOrbitRetraction_zero_iff A v.val).mp v.property

/-- Explicit continuous linear splitting of the native tangent field at
the center, with inverse H+V_X, without a numerical rank assumption. -/
def actualRowOrbitSplit (A : Z) : M ≃L[ℝ] (ActualRowHorizontal A × N) := by
  let D := actualRowOrbitRetraction A
  let V := actualUnitaryOrbitDerivative A
  let P := actualRowHorizontalProjection A
  let f := P.prod D
  refine
    { toLinearEquiv :=
        { toFun := f
          invFun := fun q ↦ q.1.val + V q.2
          map_add' := f.map_add
          map_smul' := f.map_smul
          left_inv := ?_
          right_inv := ?_ }
      continuous_toFun := f.continuous
      continuous_invFun := (continuous_subtype_val.comp continuous_fst).add
        (V.continuous.comp continuous_snd) }
  · intro v
    exact sub_add_cancel v (V (D v))
  · intro q
    have hq : D q.1.val = 0 := q.1.property
    have hD : D (q.1.val + V q.2) = q.2 := by
      rw [map_add,hq,actualRowOrbitRetraction_rightInverse A q.2,zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change (P (q.1.val + V q.2)).val = q.1.val
      change q.1.val + V q.2 - V (D (q.1.val + V q.2)) = q.1.val
      rw [hD,add_sub_cancel_right]
    · exact hD

theorem actualRowOrbitSplit_apply (A : Z) (v : M) :
    actualRowOrbitSplit A v = (actualRowHorizontalProjection A v,actualRowOrbitRetraction A v) := rfl

theorem actualRowOrbitSplit_symm_apply (A : Z) (q : ActualRowHorizontal A × N) :
    (actualRowOrbitSplit A).symm q = q.1.val + actualUnitaryOrbitDerivative A q.2 := rfl

/-- The actual projector jet on this horizontal complement has the
literal ambient left inverse D↦AD. Thus its restriction loses no
horizontal directions. -/
theorem actualRowProjectorHorizontal_leftInverse (A : Z) (v : ActualRowHorizontal A) :
    A.val * actualRowProjectorDifferential A v.val = actualRowInclusionDifferential A v.val := by
  let B := actualRowInclusionDifferential A v.val
  have hBA : B * A.valᴴ = 0 := actualRowHorizontal_matrix A v
  have hAB : A.val * Bᴴ = 0 := by
    have h := congrArg Matrix.conjTranspose hBA
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_zero]
      using h
  rw [actualRowProjectorDifferential_eq,ContinuousLinearMap.comp_apply,actualRowProjectorAmbientJet_apply]
  change A.val * (A.valᴴ * B + Bᴴ * A.val) = B
  rw [Matrix.mul_add,← Matrix.mul_assoc A.val A.valᴴ,A.property,Matrix.one_mul,
    ← Matrix.mul_assoc A.val Bᴴ,hAB,Matrix.zero_mul,add_zero]

#print axioms actualRowGauge_center
#print axioms actualRowGauge_zero_iff
#print axioms actualRowOrbitRetraction_matrix
#print axioms actualRowOrbitRetraction_rightInverse
#print axioms actualRowOrbitRetraction_zero_iff
#print axioms actualRowHorizontalProjection_matrix
#print axioms actualRowHorizontal_matrix
#print axioms actualRowOrbitSplit_apply
#print axioms actualRowOrbitSplit_symm_apply
#print axioms actualRowProjectorHorizontal_leftInverse
end CannasHarness.Smooth.HW20ActualRowTransverse
