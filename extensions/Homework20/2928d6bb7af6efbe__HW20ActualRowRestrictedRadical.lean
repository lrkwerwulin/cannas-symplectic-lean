import CannasHarness.HW20ActualRowRestrictedForm

/-! Exact radical of the actual restricted rectangular form in HW20(1).
The orbit annihilation comes from traces of products of skew-adjoint
matrices; nondegeneracy uses the real native horizontal complement and
its actual complex-matrix model, not a rank/comparison hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 690000

noncomputable section
open Function Set
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff BigOperators

namespace CannasHarness.Smooth.HW20ActualRowRestrictedRadical

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowIntrinsic
open CannasHarness.Smooth.HW20ActualUnitaryTangent
open CannasHarness.Smooth.HW20ActualUnitaryOrbitJet
open CannasHarness.Smooth.HW20ActualRowTransverse
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowHorizontalModel
open CannasHarness.Smooth.HW20ActualRowQuotientSplit
open CannasHarness.Smooth.HW20ActualRowQuotientOrbitKernel
open CannasHarness.Smooth.HW20ActualRowRestrictedForm

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "M" => ActualRowFixedModel ι κ
local notation "N" => ActualRowFixedModel ι ι
local notation "R" => Matrix ι κ ℂ
local notation "S" => Matrix ι ι ℂ
local notation "E" => Matrix ι (ActualRowComplementIndex ι κ) ℂ

omit [DecidableEq ι] in
private theorem trace_im_skew_product (U V : S) (hU : Uᴴ = -U) (hV : Vᴴ = -V) :
    (Matrix.trace (U * V)).im = 0 := by
  have h : star (Matrix.trace (U * V)) = Matrix.trace (U * V) := by
    rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hV,hU,neg_mul_neg,
      Matrix.trace_mul_comm V U]
  have h' := congrArg Complex.im h
  simp only [Complex.star_def,Complex.conj_im] at h'
  linarith

theorem actualRowRestrictedTwoForm_add_left (A : Z) (u v w : M) :
    actualRowRestrictedTwoForm A ![u+v,w] =
      actualRowRestrictedTwoForm A ![u,w] + actualRowRestrictedTwoForm A ![v,w] := by
  simp only [actualRowRestrictedTwoForm_trace,map_add,Matrix.conjTranspose_add,
    Matrix.mul_add,Matrix.trace_add,Complex.add_im]

theorem actualRowRestrictedTwoForm_swap (A : Z) (u v : M) :
    actualRowRestrictedTwoForm A ![v,u] = - actualRowRestrictedTwoForm A ![u,v] := by
  rw [actualRowRestrictedTwoForm_trace,actualRowRestrictedTwoForm_trace]
  let U := actualRowInclusionDifferential A u
  let V := actualRowInclusionDifferential A v
  have h : Matrix.trace (U * Vᴴ) = star (Matrix.trace (V * Uᴴ)) := by
    rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  change (Matrix.trace (U * Vᴴ)).im = -(Matrix.trace (V * Uᴴ)).im
  rw [h,Complex.star_def,Complex.conj_im]

/-- Pairing an actual orbit jet and a native tangent vanishes, on the
true original zero level and with the actual positive sign. -/
theorem actualRowRestrictedTwoForm_orbit_left (A : Z) (n : N) (v : M) :
    actualRowRestrictedTwoForm A ![actualUnitaryOrbitDerivative A n,v] = 0 := by
  let X : S := (actualUnitaryIdentitySkewEquiv ι n).val
  let V : R := actualRowInclusionDifferential A v
  have hX : Xᴴ = -X := (actualUnitaryIdentitySkewEquiv ι n).property
  have hGram : A.val * Vᴴ + V * A.valᴴ = 0 :=
    (actualRowInclusionDifferential_range_iff A V).mp ⟨v,rfl⟩
  have hV : (V * A.valᴴ)ᴴ = -(V * A.valᴴ) := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    exact add_eq_zero_iff_eq_neg.mp hGram
  rw [actualRowRestrictedTwoForm_trace,actualUnitaryOrbitDerivative_coordinate]
  change (Matrix.trace (V * (X * A.val)ᴴ)).im = 0
  rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,hX,Matrix.mul_neg,Matrix.trace_neg,
    Complex.neg_im,trace_im_skew_product (V * A.valᴴ) X hV hX,neg_zero]

theorem actualRowRestrictedTwoForm_orbit_right (A : Z) (v : M) (n : N) :
    actualRowRestrictedTwoForm A ![v,actualUnitaryOrbitDerivative A n] = 0 := by
  rw [actualRowRestrictedTwoForm_swap A (actualUnitaryOrbitDerivative A n) v,
    actualRowRestrictedTwoForm_orbit_left,neg_zero]

/-- On true horizontal tangent coordinates the original trace pairing
is exactly the unrestricted standard form in the common model. -/
theorem actualRowRestrictedTwoForm_horizontal (A : Z) (U V : E) :
    actualRowRestrictedTwoForm A
      ![((actualNativeRowHorizontalEquiv A).symm U).val,
        ((actualNativeRowHorizontalEquiv A).symm V).val] =
      actualRectangularStandardForm ι (ActualRowComplementIndex ι κ) ![U,V] := by
  rw [actualRowRestrictedTwoForm_trace,actualNativeRowHorizontalEquiv_symm_matrix,
    actualNativeRowHorizontalEquiv_symm_matrix,actualRectangularStandardForm_trace]
  let J := actualRowComplementColumns A
  change (Matrix.trace ((V * Jᴴ) * (U * Jᴴ)ᴴ)).im = _
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc,
    Matrix.mul_assoc V Jᴴ J,show Jᴴ * J = 1 from actualRowComplementColumns_isometric A,Matrix.mul_one]

theorem actualRowRestrictedTwoForm_horizontal_zero_iff (A : Z) (h : ActualRowHorizontal A) :
    (∀ k : ActualRowHorizontal A, actualRowRestrictedTwoForm A ![h.val,k.val] = 0) ↔ h = 0 := by
  let L := actualNativeRowHorizontalEquiv A
  constructor
  · intro hz
    have hh := actualRowRestrictedTwoForm_horizontal A (L h) (Complex.I • L h)
    change actualRowRestrictedTwoForm A
      ![(L.symm (L h)).val,(L.symm (Complex.I • L h)).val] = _ at hh
    rw [L.symm_apply_apply] at hh
    have hzero := hh.symm.trans (hz (L.symm (Complex.I • L h)))
    apply L.injective
    exact ((actualRectangularStandardForm_self_phase_eq_zero_iff (L h)).mp hzero).trans (map_zero L).symm
  · rintro rfl k
    rw [actualRowRestrictedTwoForm_trace]
    simp

/-- Set of zero contractions of the actual native restricted two-form. -/
def actualRowRestrictedRadical (A : Z) : Set M :=
  {v | ∀ w, actualRowRestrictedTwoForm A ![v,w] = 0}

/-- Exact pointwise radical, with genuine explicit orbit witness. -/
theorem actualRowRestrictedRadical_orbit (A : Z) :
    actualRowRestrictedRadical A = ↑(actualUnitaryOrbitDerivative A).range := by
  ext v
  change (∀ w, actualRowRestrictedTwoForm A ![v,w] = 0) ↔
    ∃ n : N, actualUnitaryOrbitDerivative A n = v
  let p := actualRowOrbitSplit A v
  have hv : p.1.val + actualUnitaryOrbitDerivative A p.2 = v :=
    (actualRowOrbitSplit_symm_apply A p).symm.trans ((actualRowOrbitSplit A).symm_apply_apply v)
  constructor
  · intro h
    have hh : p.1 = 0 := (actualRowRestrictedTwoForm_horizontal_zero_iff A p.1).mp (fun k ↦ by
      have hk := h k.val
      rw [← hv,actualRowRestrictedTwoForm_add_left,actualRowRestrictedTwoForm_orbit_left,add_zero] at hk
      exact hk)
    rw [hh,Submodule.coe_zero,zero_add] at hv
    exact ⟨p.2,hv⟩
  · rintro ⟨n,rfl⟩ w
    exact actualRowRestrictedTwoForm_orbit_left A n w

/-- The original restricted paired tangent directions are precisely
the true differential kernel of the original native quotient map. -/
theorem actualRowRestrictedRadical_quotient (A : Z) :
    actualRowRestrictedRadical A = ↑(actualRowQuotientDifferential A).ker := by
  rw [actualRowRestrictedRadical_orbit,actualRowQuotientDifferential_ker]

#print axioms actualRowRestrictedTwoForm_add_left
#print axioms actualRowRestrictedTwoForm_swap
#print axioms actualRowRestrictedTwoForm_orbit_left
#print axioms actualRowRestrictedTwoForm_orbit_right
#print axioms actualRowRestrictedTwoForm_horizontal
#print axioms actualRowRestrictedTwoForm_horizontal_zero_iff
#print axioms actualRowRestrictedRadical_orbit
#print axioms actualRowRestrictedRadical_quotient
end CannasHarness.Smooth.HW20ActualRowRestrictedRadical
