import CannasHarness.Chapter21ActualHW16HermitianStabilizerVelocities
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-! The literal KKS expression descends to the space of actual velocities
of unitary-lifted curves in the Hermitian orbit. The embedded-manifold and
closed-differential-form parts of the exercise are separate. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Matrix Matrix.Norms.Operator
namespace CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
local notation "K" => skewAdjoint M
attribute [local instance] hw16MatrixContinuousStar

omit [Fintype ι] [DecidableEq ι] in
theorem hw16SkewMatrix (X : K) : (X:M)ᴴ = -(X:M) :=
  (Matrix.star_eq_conjTranspose (X : M)).symm.trans (skewAdjoint.mem_iff.mp X.property)

omit [DecidableEq ι] in
def hw16HermitianVelocityLinear (ξ : H) : K →ₗ[ℝ] H :=
  ((hw16AdjointRightLinear ξ).comp (skewAdjoint.submodule ℝ M).subtype).codRestrict
    (selfAdjoint.submodule ℝ M) fun X => selfAdjoint.mem_iff.mpr
      ((Matrix.star_eq_conjTranspose _).trans
        (hw16AdjointRight_hermitian (hw16SelfAdjoint_matrix_eq ξ) (hw16SkewMatrix X)))

omit [DecidableEq ι] in
theorem hw16HermitianVelocityLinear_coe (ξ : H) (X : K) :
    hw16HermitianVelocityLinear ξ X = ⟨(X:M)*(ξ:M)-(ξ:M)*(X:M),
      (hw16HermitianVelocityLinear ξ X).property⟩ := rfl

omit [DecidableEq ι] in
def hw16LiftableOrbitVelocities (ξ : H) : Submodule ℝ H :=
  LinearMap.range (hw16HermitianVelocityLinear ξ)

omit [DecidableEq ι] in
def hw16VelocityToRange (ξ : H) : K →ₗ[ℝ] hw16LiftableOrbitVelocities ξ :=
  (hw16HermitianVelocityLinear ξ).rangeRestrict

omit [Fintype ι] [DecidableEq ι] in
private theorem hw16HermitianPart_identity (ξ : H) : selfAdjointPartL ℝ M ξ = ξ := by
  apply Subtype.ext
  have h : IsSelfAdjoint (ξ:M) := selfAdjoint.mem_iff.mp ξ.property
  exact h.coe_selfAdjointPart_apply ℝ

/-- An arbitrary smooth real curve in the unitary group differentiates to
exactly the stated commutator in the native Hermitian space. -/
theorem hw16HermitianOrbitCurve_hasDerivAt (ξ : H) (A : ℝ → U) (h0 : A 0 = 1) (X : K)
    (hA : HasDerivAt (fun t : ℝ => (A t : M)) (X:M) 0) :
    HasDerivAt (fun t : ℝ => (hw16HermitianUnitaryAction (ι := ι)).smul (A t) ξ)
      (hw16HermitianVelocityLinear ξ X) 0 := by
  have h0M : (A 0 : M) = 1 := congrArg Subtype.val h0
  have h := (hA.mul_const (ξ:M)).mul (hw16HasDerivAt_star hA)
  change HasDerivAt (fun t : ℝ => (A t:M)*(ξ:M)*star (A t:M))
    ((X:M)*(ξ:M)*star (A 0:M)+(A 0:M)*(ξ:M)*star (X:M)) 0 at h
  rw [h0M,star_one,mul_one,one_mul,Matrix.star_eq_conjTranspose,hw16SkewMatrix X,Matrix.mul_neg,
    ← sub_eq_add_neg] at h
  let P : M →L[ℝ] H := selfAdjointPartL ℝ M
  have hP := P.hasFDerivAt.comp_hasDerivAt 0 h
  have hPfun : P ∘ (fun t : ℝ => (A t:M)*(ξ:M)*star (A t:M)) =
      (fun t : ℝ => (hw16HermitianUnitaryAction (ι := ι)).smul (A t) ξ) := by
    funext t
    rw [Function.comp_apply,Matrix.star_eq_conjTranspose]
    exact hw16HermitianPart_identity ((hw16HermitianUnitaryAction (ι := ι)).smul (A t) ξ)
  have hPval : P ((X:M)*(ξ:M)-(ξ:M)*(X:M)) = hw16HermitianVelocityLinear ξ X :=
    hw16HermitianPart_identity (hw16HermitianVelocityLinear ξ X)
  rw [hPfun,hPval] at hP
  exact hP

theorem hw16Mem_liftableOrbitVelocities_iff (ξ v : H) :
    v ∈ hw16LiftableOrbitVelocities ξ ↔ ∃ A : ℝ → U, A 0 = 1 ∧
      ContDiff ℝ ∞ (fun t : ℝ => (A t : M)) ∧
      HasDerivAt (fun t : ℝ => (hw16HermitianUnitaryAction (ι := ι)).smul (A t) ξ) v 0 := by
  change (∃ X : K, hw16HermitianVelocityLinear ξ X = v) ↔ _
  constructor
  · rintro ⟨X,rfl⟩
    let A : ℝ → U := hw16UnitaryExpCurve (X:M) (hw16SkewMatrix X)
    have h0 : A 0 = 1 := by
      change hw16UnitaryExpCurve (X:M) (hw16SkewMatrix X) 0 = 1
      exact hw16UnitaryExpCurve_zero (X:M) (hw16SkewMatrix X)
    exact ⟨A,h0,hw16UnitaryExpCurve_smooth (X:M) (hw16SkewMatrix X),
      hw16HermitianOrbitCurve_hasDerivAt ξ A h0 X
        (hw16UnitaryExpCurve_hasDerivAt_zero (X:M) (hw16SkewMatrix X))⟩
  · rintro ⟨A,h0,hSmooth,hv⟩
    have hA := (hSmooth.differentiable (by simp) 0).hasDerivAt
    let X : K := ⟨deriv (fun t : ℝ => (A t:M)) 0, skewAdjoint.mem_iff.mpr
      ((Matrix.star_eq_conjTranspose _).trans (hw16UnitaryCurve_velocity_skew A h0 _ hA))⟩
    exact ⟨X,(hw16HermitianOrbitCurve_hasDerivAt ξ A h0 X hA).unique hv⟩

omit [DecidableEq ι] in
def hw16OmegaSkew (ξ : H) : LinearMap.BilinForm ℝ K :=
  (hw16OmegaRealForm (ξ:M)).comp (skewAdjoint.submodule ℝ M).subtype (skewAdjoint.submodule ℝ M).subtype

omit [DecidableEq ι] in
private theorem hw16OmegaSkew_antisymm (ξ : H) (X Y : K) :
    hw16OmegaSkew ξ X Y = -hw16OmegaSkew ξ Y X :=
  hw16OmegaRealForm_skew (ξ:M) (X:M) (Y:M)

omit [DecidableEq ι] in
def hw16VelocitySection (ξ : H) : hw16LiftableOrbitVelocities ξ →ₗ[ℝ] K :=
  Classical.choose ((hw16VelocityToRange ξ).exists_rightInverse_of_surjective
    (hw16HermitianVelocityLinear ξ).range_rangeRestrict)

omit [DecidableEq ι] in
private theorem hw16VelocitySection_rightInverse (ξ : H) (v : hw16LiftableOrbitVelocities ξ) :
    hw16VelocityToRange ξ (hw16VelocitySection ξ v) = v :=
  LinearMap.congr_fun (Classical.choose_spec ((hw16VelocityToRange ξ).exists_rightInverse_of_surjective
    (hw16HermitianVelocityLinear ξ).range_rangeRestrict)) v

omit [DecidableEq ι] in
private theorem hw16VelocityToRange_zero (ξ : H) (X : K) :
    hw16VelocityToRange ξ X = 0 ↔ (X:M)*(ξ:M)-(ξ:M)*(X:M) = 0 :=
  ⟨fun h => congrArg (fun v : hw16LiftableOrbitVelocities ξ => ((v:H):M)) h,
   fun h => Subtype.ext (Subtype.ext h)⟩

omit [DecidableEq ι] in
private theorem hw16OmegaSkew_right_eq_of_velocity_eq (ξ : H) (X Y Z : K)
    (h : hw16VelocityToRange ξ Y = hw16VelocityToRange ξ Z) :
    hw16OmegaSkew ξ X Y = hw16OmegaSkew ξ X Z := by
  have h0 : hw16VelocityToRange ξ (Y-Z) = 0 := by rw [map_sub,h,sub_self]
  have hc := (hw16VelocityToRange_zero ξ (Y-Z)).1 h0
  have hv : hw16OmegaSkew ξ X (Y-Z) = 0 :=
    (homework16_2_skew_hermitian_kernel (hw16SelfAdjoint_matrix_eq ξ) (hw16SkewMatrix (Y-Z))).2 hc
      X (hw16SkewMatrix X)
  exact sub_eq_zero.mp (by rw [← map_sub]; exact hv)

omit [DecidableEq ι] in
private theorem hw16OmegaSkew_left_eq_of_velocity_eq (ξ : H) (X Y Z : K)
    (h : hw16VelocityToRange ξ X = hw16VelocityToRange ξ Y) :
    hw16OmegaSkew ξ X Z = hw16OmegaSkew ξ Y Z := by
  rw [hw16OmegaSkew_antisymm ξ X Z,hw16OmegaSkew_antisymm ξ Y Z,
    hw16OmegaSkew_right_eq_of_velocity_eq ξ Z X Y h]

omit [DecidableEq ι] in
/-- A genuine real bilinear form on the literal range of orbit velocities.
The arbitrary linear splitting is eliminated by the next pullback theorem. -/
def hw16OrbitVelocityForm (ξ : H) : LinearMap.BilinForm ℝ (hw16LiftableOrbitVelocities ξ) :=
  (hw16OmegaSkew ξ).comp (hw16VelocitySection ξ) (hw16VelocitySection ξ)

omit [DecidableEq ι] in
theorem hw16OrbitVelocityForm_pullback (ξ : H) (X Y : K) :
    hw16OrbitVelocityForm ξ (hw16VelocityToRange ξ X) (hw16VelocityToRange ξ Y) =
      hw16OmegaRealForm (ξ:M) X Y := by
  change hw16OmegaSkew ξ (hw16VelocitySection ξ (hw16VelocityToRange ξ X))
    (hw16VelocitySection ξ (hw16VelocityToRange ξ Y)) = hw16OmegaSkew ξ X Y
  rw [hw16OmegaSkew_left_eq_of_velocity_eq ξ _ X _ (hw16VelocitySection_rightInverse ξ _),
    hw16OmegaSkew_right_eq_of_velocity_eq ξ X _ Y (hw16VelocitySection_rightInverse ξ _)]

omit [DecidableEq ι] in
theorem hw16OrbitVelocityForm_unique (ξ : H)
    (b : LinearMap.BilinForm ℝ (hw16LiftableOrbitVelocities ξ))
    (hb : ∀ X Y : K, b (hw16VelocityToRange ξ X) (hw16VelocityToRange ξ Y) =
      hw16OmegaRealForm (ξ:M) X Y) : b = hw16OrbitVelocityForm ξ := by
  ext v w
  rw [← hw16VelocitySection_rightInverse ξ v,← hw16VelocitySection_rightInverse ξ w,
    hb,hw16OrbitVelocityForm_pullback]

omit [DecidableEq ι] in
theorem hw16OrbitVelocityForm_antisymm (ξ : H) (v w : hw16LiftableOrbitVelocities ξ) :
    hw16OrbitVelocityForm ξ v w = -hw16OrbitVelocityForm ξ w v :=
  hw16OmegaSkew_antisymm ξ _ _

omit [DecidableEq ι] in
theorem hw16OrbitVelocityForm_alternating (ξ : H) : (hw16OrbitVelocityForm ξ).IsAlt := by
  intro v
  change hw16OmegaRealForm (ξ:M) (hw16VelocitySection ξ v) (hw16VelocitySection ξ v) = 0
  rw [hw16OmegaRealForm_eq_literal_re,hw16OmegaLiteral,sub_self,Matrix.zero_mul,
    Matrix.trace_zero,mul_zero,Complex.zero_re]

omit [DecidableEq ι] in
private theorem hw16OrbitVelocityForm_separatingRight (ξ : H) (v : hw16LiftableOrbitVelocities ξ)
    (h : ∀ w, hw16OrbitVelocityForm ξ w v = 0) : v = 0 := by
  let X := hw16VelocitySection ξ v
  have hX : hw16VelocityToRange ξ X = v := hw16VelocitySection_rightInverse ξ v
  have hr : ∀ Y : M, Yᴴ = -Y → hw16OmegaRealForm (ξ:M) Y X = 0 := by
    intro Y hY
    let y : K := ⟨Y,skewAdjoint.mem_iff.mpr ((Matrix.star_eq_conjTranspose _).trans hY)⟩
    have hh := hw16OrbitVelocityForm_pullback ξ y X
    rw [hX,h _] at hh
    exact hh.symm
  have hk := (homework16_2_skew_hermitian_kernel (hw16SelfAdjoint_matrix_eq ξ) (hw16SkewMatrix X)).1 hr
  exact hX.symm.trans ((hw16VelocityToRange_zero ξ X).2 hk)

omit [DecidableEq ι] in
theorem hw16OrbitVelocityForm_nondegenerate (ξ : H) : (hw16OrbitVelocityForm ξ).Nondegenerate := by
  constructor
  · intro v h
    apply hw16OrbitVelocityForm_separatingRight ξ v
    intro w
    rw [hw16OrbitVelocityForm_antisymm ξ w v,h w,neg_zero]
  · exact hw16OrbitVelocityForm_separatingRight ξ

#print axioms hw16HermitianOrbitCurve_hasDerivAt
#print axioms hw16Mem_liftableOrbitVelocities_iff
#print axioms hw16OrbitVelocityForm_pullback
#print axioms hw16OrbitVelocityForm_unique
#print axioms hw16OrbitVelocityForm_alternating
#print axioms hw16OrbitVelocityForm_nondegenerate
end CannasHarness.Smooth.Ch21HW16
