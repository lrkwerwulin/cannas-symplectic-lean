import CannasHarness.Chapter24ActualSO3AngularVectorRegular

/-! Cannas da Silva §24.4, PDF p. 158:b002. Regularity of the literal signed native shift. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 65000

noncomputable section
open Set Function Matrix
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator Topology

namespace CannasHarness.Chapter24ActualSO3AngularDualRegular

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentExterior Chapter22ActualSO3CotangentJoint
  Chapter22ActualSO3NativeAngular Chapter22ActualSO3CoadjointAngular Chapter22ActualSO3AxialRiesz
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3NativeKksMoment
  Chapter24ActualSO3ShiftedProduct Chapter24ActualSO3AngularRadiusRegular
  Chapter24ActualSO3AngularVectorRegular

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold
local notation "IG" => (𝓘(ℝ,Skew))
local notation "IC" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
local notation "IP" => (𝓘(ℝ,Position))
local notation "IDu" => (𝓘(ℝ,NativeSkewDual))
local notation "IR" => (𝓘(ℝ,ℝ))



private theorem nativeAxialToDual_mfderiv (y : Position) :
    mfderiv IP IDu (fun a : Position => actualDualAxialIdentification a) y =
      actualDualAxialIdentification.toContinuousLinearMap := by
  have h := ContinuousLinearEquiv.hasFDerivAt (𝕜 := ℝ) (E := Position) (F := NativeSkewDual)
    (x := y) actualDualAxialIdentification
  rw [mfderiv_eq_fderiv]
  exact h.fderiv

private theorem nativeAxialToDual_mdifferentiableAt (y : Position) :
    MDifferentiableAt IP IDu (fun a : Position => actualDualAxialIdentification a) y := by
  have hF := ContinuousLinearEquiv.hasFDerivAt (𝕜 := ℝ) (E := Position) (F := NativeSkewDual)
    (x := y) actualDualAxialIdentification
  exact (HasFDerivAt.hasMFDerivAt (𝕜 := ℝ) (E := Position) (E' := NativeSkewDual)
    (f := fun a => actualDualAxialIdentification a) hF).mdifferentiableAt

private theorem nativeAngularAxial_mdifferentiableAt (q : NativeCotangent) :
    MDifferentiableAt IC IP actualNativeAngularMomentum q := by
  let R : NativeSkewDual →L[ℝ] Position := actualDualAxialIdentification.symm.toContinuousLinearMap
  have hEq : actualNativeAngularMomentum = R ∘ actualSO3AngularDual := by
    funext p
    change actualNativeAngularMomentum p = actualDualAxialIdentification.symm (actualSO3AngularDual p)
    rw [actualAngularDual_in_axial_Riesz,actualDualAxialIdentification.symm_apply_apply]
  let y := actualSO3AngularDual q
  have hF := ContinuousLinearEquiv.hasFDerivAt (𝕜 := ℝ) (E := NativeSkewDual) (F := Position)
    (x := y) actualDualAxialIdentification.symm
  have hr : MDifferentiableAt IDu IP (R : NativeSkewDual → Position) y :=
    (HasFDerivAt.hasMFDerivAt (𝕜 := ℝ) (E := NativeSkewDual) (E' := Position)
      (f := fun a => actualDualAxialIdentification.symm a) hF).mdifferentiableAt
  rw [hEq]
  exact hr.comp q
    ((Chapter24ActualSO3CoadjointShiftRank.actualSO3AngularDual_smooth q).mdifferentiableAt
      (by simp))

/-- The differential of the actual real dual moment is the calibrated
linear postcomposition of the very same native angular-vector differential. -/
theorem actualAngularDualDifferential_eq_axial (q : NativeCotangent) :
    mfderiv IC IDu actualSO3AngularDual q =
      actualDualAxialIdentification.toContinuousLinearMap.comp (actualAngularAxialDifferential q) := by
  let R : Position → NativeSkewDual := fun a => actualDualAxialIdentification a
  have h := mfderiv_comp (I := IC) (I' := IP) (I'' := IDu) (f := actualNativeAngularMomentum)
    (g := R) q (nativeAxialToDual_mdifferentiableAt (actualNativeAngularMomentum q))
    (nativeAngularAxial_mdifferentiableAt q)
  have hEq : R ∘ actualNativeAngularMomentum = actualSO3AngularDual :=
    funext fun p => (actualAngularDual_in_axial_Riesz p).symm
  have hR : mfderiv IP IDu R (actualNativeAngularMomentum q) =
      actualDualAxialIdentification.toContinuousLinearMap :=
    nativeAxialToDual_mfderiv _
  rw [hEq,hR] at h
  exact h

theorem actualAngularDualDifferential_surjective (q : NativeCotangent)
    (hq : actualNativeAngularMomentum q ≠ 0) :
    Surjective (mfderiv IC IDu actualSO3AngularDual q) := by
  rw [actualAngularDualDifferential_eq_axial]
  exact actualDualAxialIdentification.surjective.comp (actualAngularAxialDifferential_surjective q hq)

#print axioms actualAngularDualDifferential_eq_axial
#print axioms actualAngularDualDifferential_surjective

end CannasHarness.Chapter24ActualSO3AngularDualRegular
