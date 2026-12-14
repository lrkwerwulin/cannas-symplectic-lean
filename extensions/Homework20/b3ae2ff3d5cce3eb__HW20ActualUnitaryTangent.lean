import CannasHarness.HW20ActualUnitaryRows
import CannasHarness.HW20ActualRowIntrinsic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-! Actual native unitary tangent in the square row Gram atlas. The
differential is taken on the stock unitary matrix carrier under the already
verified Gram charts, and its identity fiber is the actual skew-adjoint
submodule of the square complex matrices. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 560000

noncomputable section
open Function Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualUnitaryTangent

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualRowIntrinsic
open CannasHarness.Smooth.HW20ActualUnitaryRows

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "G" => (Matrix.unitaryGroup ι ℂ)
local notation "Sq" => ActualRowZero ι ι
local notation "S" => Matrix ι ι ℂ
local notation "N" => ActualRowFixedModel ι ι
local notation "IN" => (𝓘(ℝ,N))
local notation "IS" => (𝓘(ℝ,S))

local instance unitaryCharted : ChartedSpace N G := actualUnitaryGramChartedSpace ι
local instance squareRowCharted : ChartedSpace N Sq := actualRowLevelChartedSpace ι ι

/-- In the literal chosen extended charts the matrix-identity map is
the identity on the whole true chart target near the center. -/
theorem actualUnitarySquare_hasMFDerivAt (u : G) :
    HasMFDerivAt IN IN (actualUnitarySquare : G → Sq) u (ContinuousLinearMap.id ℝ N) := by
  let z := actualUnitarySquare u
  let C := chartAt N z
  have hz : z ∈ C.source := mem_chart_source N z
  have he : extChartAt IN u u = C z := by
    rw [extChartAt_coe,modelWithCornersSelf_coe,id_comp]
    rfl
  have hE : writtenInExtChartAt IN IN u (actualUnitarySquare : G → Sq)
      =ᶠ[𝓝 (C z)] (id : N → N) := by
    filter_upwards [C.open_target.mem_nhds (C.map_source hz)] with t ht
    simp only [writtenInExtChartAt,extChartAt_coe,extChartAt_coe_symm,
      modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
      Function.comp_apply,id_eq]
    change C (actualUnitarySquare (actualUnitarySquare.symm (C.symm t))) = t
    rw [Homeomorph.apply_symm_apply,C.right_inv ht]
  refine ⟨actualUnitarySquare.continuous.continuousAt,?_⟩
  rw [he]
  exact ((hasFDerivAt_id (C z)).congr_of_eventuallyEq hE).hasFDerivWithinAt

def actualUnitaryMatrixDifferential (u : G) : N →L[ℝ] S :=
  mfderiv IN IS (Subtype.val : G → S) u

theorem actualUnitaryMatrixDifferential_eq (u : G) :
    actualUnitaryMatrixDifferential u = actualRowInclusionDifferential (actualUnitarySquare u) := by
  have h := (actualRowInclusion_hasMFDerivAt (actualUnitarySquare u)).comp u
    (actualUnitarySquare_hasMFDerivAt u)
  rw [actualRowInclusionDifferential_eq]
  exact h.mfderiv.trans (ContinuousLinearMap.comp_id _)

theorem actualUnitaryMatrixDifferential_injective (u : G) :
    Injective (actualUnitaryMatrixDifferential u) := by
  rw [actualUnitaryMatrixDifferential_eq]
  exact actualRowInclusionDifferential_injective _

/-- At the genuine stock identity, the true native differential has
the entire skew-adjoint space as its ambient image. -/
theorem actualUnitaryIdentity_range_iff (X : S) :
    X ∈ (actualUnitaryMatrixDifferential (1 : G)).range ↔ Xᴴ = -X := by
  rw [actualUnitaryMatrixDifferential_eq,actualRowInclusionDifferential_range_iff]
  change (1 : S) * Xᴴ + X * (1 : S)ᴴ = 0 ↔ Xᴴ = -X
  rw [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,add_eq_zero_iff_eq_neg]

/-- This is the actual real skew-adjoint matrix subspace, not a
separately postulated Lie-algebra model. -/
abbrev ActualUnitarySkew (ι : Type*) [Fintype ι] :=
  ↥(skewAdjoint.submodule ℝ (Matrix ι ι ℂ))

def actualUnitaryIdentitySkew (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ActualRowFixedModel ι ι →L[ℝ] ActualUnitarySkew ι :=
  (actualUnitaryMatrixDifferential (1 : Matrix.unitaryGroup ι ℂ)).codRestrict
    (skewAdjoint.submodule ℝ (Matrix ι ι ℂ)) (by
      intro u
      change star (actualUnitaryMatrixDifferential (1 : Matrix.unitaryGroup ι ℂ) u) =
        -actualUnitaryMatrixDifferential (1 : Matrix.unitaryGroup ι ℂ) u
      rw [Matrix.star_eq_conjTranspose]
      exact (actualUnitaryIdentity_range_iff _).mp ⟨u,rfl⟩)

theorem actualUnitaryIdentitySkew_bijective :
    Bijective (actualUnitaryIdentitySkew ι) := by
  constructor
  · intro u v h
    exact actualUnitaryMatrixDifferential_injective (1 : G) (congrArg Subtype.val h)
  · intro X
    have hX : X.valᴴ = -X.val := X.property
    obtain ⟨v,hv⟩ := (actualUnitaryIdentity_range_iff X.val).mpr hX
    exact ⟨v,Subtype.ext hv⟩

/-- True coordinate tangent space at identity, continuously and linearly
identified with its actual skew-adjoint matrix image by the genuine jet. -/
def actualUnitaryIdentitySkewEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ActualRowFixedModel ι ι ≃L[ℝ] ActualUnitarySkew ι :=
  (LinearEquiv.ofBijective (actualUnitaryIdentitySkew ι).toLinearMap
    (actualUnitaryIdentitySkew_bijective (ι := ι))).toContinuousLinearEquiv

theorem actualUnitaryIdentitySkewEquiv_val (u : N) :
    (actualUnitaryIdentitySkewEquiv ι u).val = actualUnitaryMatrixDifferential (1 : G) u := rfl

#print axioms actualUnitarySquare_hasMFDerivAt
#print axioms actualUnitaryMatrixDifferential_eq
#print axioms actualUnitaryMatrixDifferential_injective
#print axioms actualUnitaryIdentity_range_iff
#print axioms actualUnitaryIdentitySkew_bijective
#print axioms actualUnitaryIdentitySkewEquiv_val
end CannasHarness.Smooth.HW20ActualUnitaryTangent
