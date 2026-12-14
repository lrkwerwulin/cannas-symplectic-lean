import CannasHarness.Chapter22ActualComplexScalarPivotProduct
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Cannas da Silva §22.2, PDF143:b011 to PDF144:b003. Actual tangent
geometry of the ordinary complex scalar orbit, in the original
nonzero-pivot open. This is the native differential of the actual
ratio projection, not a replacement projective atlas.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace CannasHarness.Chapter22ActualComplexPivotVerticalTangent
open CannasHarness.Chapter22ActualComplexScalarPivotProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => ι → ℂ
local notation "R" => PivotResidual
local notation "IV" => 𝓘(ℂ,V)

/-- The actual derivative of the ratio projection on the nonzero-pivot open. -/
def residualDifferential (i : ι) (v : V) : V →L[ℂ] R i :=
  ContinuousLinearMap.pi fun j =>
    v j.val • (-( (v i)^2)⁻¹ • ContinuousLinearMap.proj i) +
      (v i)⁻¹ • ContinuousLinearMap.proj j.val

omit [DecidableEq ι] in
theorem residualCoordinates_hasFDerivAt (i : ι) (v : V) (hv : v i ≠ 0) :
    HasFDerivAt (residualCoordinates i) (residualDifferential i v) v := by
  apply hasFDerivAt_pi.mpr
  intro j
  have hd : HasFDerivAt (fun w : V => (w i)⁻¹)
      (-( (v i)^2)⁻¹ • (ContinuousLinearMap.proj i : V →L[ℂ] ℂ)) v := by
    have hh := (hasDerivAt_inv hv).hasFDerivAt.comp v (hasFDerivAt_apply (𝕜 := ℂ) i v)
    refine hh.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro w
    change w i * (-( (v i)^2)⁻¹) = -( (v i)^2)⁻¹ * w i
    exact mul_comm _ _
  change HasFDerivAt (fun x : V => x j.val / x i) _ v
  simp only [div_eq_mul_inv]
  exact (hasFDerivAt_apply (𝕜 := ℂ) j.val v).mul hd

omit [Fintype ι] [DecidableEq ι] in
theorem residualDifferential_apply (i : ι) (v w : V) (hv : v i ≠ 0)
    (j : {j : ι // j ≠ i}) :
    residualDifferential i v w j =
      (w j.val * v i - v j.val * w i) / (v i)^2 := by
  change v j.val * (-( (v i)^2)⁻¹ * w i) + (v i)⁻¹ * w j.val = _
  field_simp [hv]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem residualDifferential_eq_zero_iff (i : ι) (v w : V) (hv : v i ≠ 0) :
    residualDifferential i v w = 0 ↔ ∃ a : ℂ, a • v = w := by
  classical
  constructor
  · intro hz
    refine ⟨w i / v i,?_⟩
    funext j
    by_cases hj : j = i
    · subst j
      exact div_mul_cancel₀ _ hv
    · let j' : {j : ι // j ≠ i} := ⟨j,hj⟩
      have h := congrFun hz j'
      rw [residualDifferential_apply i v w hv] at h
      change (w j * v i - v j * w i) / (v i)^2 = 0 at h
      have hh : w j * v i = v j * w i :=
        sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (pow_ne_zero _ hv))
      change (w i / v i) * v j = w j
      calc
        (w i / v i) * v j = (v j * w i) / v i := by field_simp [hv]
        _ = (w j * v i) / v i := by rw [hh]
        _ = w j := mul_div_cancel_right₀ _ hv
  · rintro ⟨a,rfl⟩
    funext j
    rw [residualDifferential_apply i v (a • v) hv]
    change ((a * v j.val) * v i - v j.val * (a * v i)) / (v i)^2 = 0
    have h : (a * v j.val) * v i - v j.val * (a * v i) = 0 := by ring
    rw [h,zero_div]

omit [Fintype ι] [DecidableEq ι] in
theorem residualDifferential_kernel (i : ι) (v : V) (hv : v i ≠ 0) :
    (residualDifferential i v).ker = Submodule.span ℂ {v} := by
  ext w
  exact (residualDifferential_eq_zero_iff i v w hv).trans Submodule.mem_span_singleton.symm

private def zeroPivotInsert (i : ι) : R i →L[ℂ] V :=
  ContinuousLinearMap.pi fun j => if h : j = i then 0 else ContinuousLinearMap.proj ⟨j,h⟩

/-- The derivative of the actual affine section with the pivot fixed. -/
def fixedPivotSectionDifferential (i : ι) (p : ℂ) : R i →L[ℂ] V :=
  p • zeroPivotInsert i

omit [Fintype ι] in
theorem fixedPivotSectionDifferential_at_pivot (i : ι) (p : ℂ) (r : R i) :
    fixedPivotSectionDifferential i p r i = 0 := by
  change p * (zeroPivotInsert i r i) = 0
  simp [zeroPivotInsert]

omit [Fintype ι] in
theorem fixedPivotSectionDifferential_other (i : ι) (p : ℂ) (r : R i)
    (j : {j : ι // j ≠ i}) :
    fixedPivotSectionDifferential i p r j.val = p*r j := by
  change p * (zeroPivotInsert i r j.val) = p*r j
  simp [zeroPivotInsert,j.property]

/-- Fix the scalar coordinate of the original product diffeomorphism. -/
def fixedPivotSection (i : ι) (v : pivotVectorOpen i) (r : R i) : pivotVectorOpen i :=
  joinPivotVector i (pivotCoordinate i v,r)

omit [Fintype ι] in
theorem fixedPivotSection_is_section (i : ι) (v : pivotVectorOpen i) (r : R i) :
    residualCoordinates i (fixedPivotSection i v r).val = r := by
  exact congrArg Prod.snd (split_join_orig i (pivotCoordinate i v,r))

theorem fixedPivotSection_hasFDerivAt (i : ι) (v : pivotVectorOpen i) (r : R i) :
    HasFDerivAt (fun s : R i => (fixedPivotSection i v s).val)
      (fixedPivotSectionDifferential i (v.val i)) r := by
  have he : (fun s : R i => (fixedPivotSection i v s).val) =
      (fun s => fixedPivotSectionDifferential i (v.val i) s + Pi.single i (v.val i)) := by
    funext s j
    change v.val i * pivotOneVector i s j =
      fixedPivotSectionDifferential i (v.val i) s j + (Pi.single i (v.val i) : V) j
    by_cases h : j = i
    · subst j
      rw [pivotOneVector_pivot,fixedPivotSectionDifferential_at_pivot,
        Pi.single_eq_same,mul_one,zero_add]
    · let j' : {j : ι // j ≠ i} := ⟨j,h⟩
      change v.val i * pivotOneVector i s j' = fixedPivotSectionDifferential i (v.val i) s j' +
        (Pi.single i (v.val i) : V) j
      rw [pivotOneVector_other,fixedPivotSectionDifferential_other,Pi.single_eq_of_ne h,add_zero]
  rw [he]
  exact (fixedPivotSectionDifferential i (v.val i)).hasFDerivAt.add_const _

omit [Fintype ι] in
theorem residualDifferential_right_inverse (i : ι) (v : V) (hv : v i ≠ 0) :
    RightInverse (fixedPivotSectionDifferential i (v i)) (residualDifferential i v) := by
  intro r
  funext j
  rw [residualDifferential_apply _ _ _ hv,fixedPivotSectionDifferential_other,
    fixedPivotSectionDifferential_at_pivot,mul_zero,sub_zero]
  field_simp [hv]

omit [Fintype ι] in
theorem residualDifferential_surjective (i : ι) (v : V) (hv : v i ≠ 0) :
    Function.Surjective (residualDifferential i v) :=
  (residualDifferential_right_inverse i v hv).surjective

theorem residualDifferential_rank (i : ι) (v : V) (hv : v i ≠ 0) :
    Module.finrank ℂ (residualDifferential i v).toLinearMap.range =
      Fintype.card {j : ι // j ≠ i} := by
  rw [LinearMap.range_eq_top.mpr (residualDifferential_surjective i v hv),finrank_top]
  exact Module.finrank_fintype_fun_eq_card ℂ

omit [DecidableEq ι] in
private theorem pivotExtChart_apply (i : ι) (v w : pivotVectorOpen i) :
    extChartAt IV v w = w.val := rfl

omit [DecidableEq ι] in
private theorem pivotExtChart_source (i : ι) (v : pivotVectorOpen i) :
    (extChartAt IV v).source = Set.univ := by
  rw [extChartAt_source,Opens.chartAt_eq,OpenPartialHomeomorph.subtypeRestr_source,chartAt_self_eq]
  simp

/-- Actual native manifold derivative on the existing open total-space subtype. -/
theorem residualOnPivot_hasMFDerivAt (i : ι) (v : pivotVectorOpen i) :
    HasMFDerivAt IV 𝓘(ℂ,R i) (fun w : pivotVectorOpen i => residualCoordinates i w.val)
      v (residualDifferential i v.val) := by
  have h := residualCoordinates_hasFDerivAt i v.val v.property
  have he : (fun w : V => residualCoordinates i (((extChartAt IV v).symm w).val))
      =ᶠ[𝓝 v.val] residualCoordinates i := by
    filter_upwards [(pivotVectorOpen i).isOpen.mem_nhds v.property] with w hw
    let q : pivotVectorOpen i := ⟨w,hw⟩
    have hq : q ∈ (extChartAt IV v).source := by
      rw [pivotExtChart_source]
      exact mem_univ _
    have hi := (extChartAt IV v).left_inv hq
    rw [pivotExtChart_apply] at hi
    exact congrArg (fun z : pivotVectorOpen i => residualCoordinates i z.val) hi
  refine ⟨h.continuousAt.comp continuous_subtype_val.continuousAt,?_⟩
  rw [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,id_comp,
    ModelWithCorners.range_eq_univ,pivotExtChart_apply]
  exact (h.congr_of_eventuallyEq he).hasFDerivWithinAt

theorem residualOnPivot_mfderiv (i : ι) (v : pivotVectorOpen i) :
    mfderiv IV 𝓘(ℂ,R i) (fun w : pivotVectorOpen i => residualCoordinates i w.val) v =
      residualDifferential i v.val :=
  (residualOnPivot_hasMFDerivAt i v).mfderiv

/- Genuine real radial and phase derivatives. The phase is only one
real direction inside the complex vertical line. -/
omit [DecidableEq ι] in
theorem actualRadialScalar_derivative (v : V) :
    HasDerivAt (fun t : ℝ => Real.exp t • v) v 0 := by
  simpa only [Real.exp_zero,one_smul] using (Real.hasDerivAt_exp (0 : ℝ)).smul_const v

theorem actualCircleAngle_norm (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I t

omit [DecidableEq ι] in
theorem actualCirclePhase_derivative (v : V) :
    HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)) • v) (Complex.I • v) 0 := by
  let L : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have h : HasFDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) L 0 := L.hasFDerivAt
  have hh := (h.cexp.smul_const v).hasDerivAt
  simpa [L] using hh

omit [Fintype ι] [DecidableEq ι] in
theorem radial_not_real_phase_line (i : ι) (v : V) (hv : v i ≠ 0) :
    ¬ ∃ t : ℝ, t • (Complex.I • v) = v := by
  rintro ⟨t,ht⟩
  have he := congrFun ht i
  change (t : ℂ) * (Complex.I * v i) = v i at he
  have hsc : (t : ℂ) * Complex.I = 1 := mul_right_cancel₀ hv (by
    rw [mul_assoc,one_mul]
    exact he)
  have h := congrArg Complex.re hsc
  simp [Complex.mul_re] at h

#print axioms residualCoordinates_hasFDerivAt
#print axioms residualDifferential_apply
#print axioms residualDifferential_kernel
#print axioms fixedPivotSection_is_section
#print axioms fixedPivotSection_hasFDerivAt
#print axioms residualDifferential_right_inverse
#print axioms residualDifferential_rank
#print axioms residualOnPivot_mfderiv
#print axioms actualRadialScalar_derivative
#print axioms actualCirclePhase_derivative
#print axioms radial_not_real_phase_line

end CannasHarness.Chapter22ActualComplexPivotVerticalTangent
