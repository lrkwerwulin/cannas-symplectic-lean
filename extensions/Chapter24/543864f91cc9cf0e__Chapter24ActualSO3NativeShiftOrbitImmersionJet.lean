import CannasHarness.Chapter24ActualSO3NativeShiftLevelAction

/-! Cannas da Silva §24.4 (printed p. 150 / PDF p. 158:b002).
Injectivity of the actual diagonal orbit derivative at shifted zero and
of its actual local zero-coordinate derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000

noncomputable section
open Set Function Filter Matrix
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator Topology

namespace CannasHarness.Chapter24ActualSO3NativeShiftOrbitImmersionJet

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentExterior Chapter22ActualSO3AxialRiesz
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3CoadjointOrbitAction
  Chapter24ActualSO3ShiftedProduct Chapter24ActualSO3AngularRadiusRegular
  Chapter24ActualSO3AngularRadiusLevelChart Chapter24ActualSO3NativeShiftedZeroChart
  Chapter24ActualSO3NativeShiftRegular Chapter24ActualSO3NativeShiftLevelInclusion
  Chapter24ActualSO3NativeShiftLevelAction

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

variable {x : Position} {hx : x ≠ 0}
local notation "VShift" => (ActualShiftTangent x)
local notation "IC" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
local notation "IO" => (𝓘(ℝ,OrthogonalPlane x))
local notation "IS" => (ModelWithCorners.prod IC IO)
local notation "IDu" => (𝓘(ℝ,NativeSkewDual))
local notation "IR" => (𝓘(ℝ,ℝ))

/-- The derivative of the scalar moment component is exactly evaluation of
the true full native dual-valued differential, with the original pairing. -/
theorem actualNativeShiftDifferential_evaluate
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x)
    (B : Skew) (v : VShift) :
    letI := actualCoadjointRotatedChartedSpace A
    mfderiv IS IR (fun w : ActualShiftSpace x => actualNativeShiftMoment w B) z v =
      actualNativeShiftDifferential A z v B := by
  letI := actualCoadjointRotatedChartedSpace A
  let L : NativeSkewDual →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ B
  let D := actualNativeShiftDifferential A z
  have hL : HasFDerivAt (L : NativeSkewDual → ℝ) L (actualNativeShiftMoment z) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := NativeSkewDual) (F := ℝ)
      L (x := actualNativeShiftMoment z)
  have hLM : HasMFDerivAt IDu IR (L : NativeSkewDual → ℝ) (actualNativeShiftMoment z) L :=
    HasFDerivAt.hasMFDerivAt (𝕜 := ℝ) (E := NativeSkewDual) (E' := ℝ)
      (f := (L : NativeSkewDual → ℝ)) hL
  have hM : HasMFDerivAt IS IDu (@actualNativeShiftMoment x) z D :=
    ((actualNativeShiftMoment_smooth A z).mdifferentiableAt (by simp)).hasMFDerivAt
  have hC : HasMFDerivAt IS IR (fun w : ActualShiftSpace x => actualNativeShiftMoment w B) z
      (L.comp D) :=
    HasMFDerivAt.comp (I := IS) (I' := IDu) (I'' := IR)
      (f := @actualNativeShiftMoment x) (g := (L : NativeSkewDual → ℝ)) z hLM hM
  exact congrArg (fun F : VShift →L[ℝ] ℝ => F v) hC.mfderiv

/-- Pair the actual infinitesimal native orbit derivative against the
true signed product tensor. The right side uses the whole original
dual-valued moment differential rather than a separately supplied row. -/
theorem actualShiftLevelOrbitDerivative_true_dual_pair
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x)
    (B : Skew) (v : VShift) :
    actualNativeShiftForm A z ![actualShiftLevelOrbitDerivative A z 1 B,v] =
      actualNativeShiftDifferential A z v B :=
  (actualNativeShiftMoment_Hamilton A B z v).trans (actualNativeShiftDifferential_evaluate A z B v)

private theorem skew_separated_by_actual_dual (B C : Skew)
    (h : ∀ ξ : NativeSkewDual, ξ B = ξ C) : B = C := by
  let a := actualAxialIdentification.symm (B-C)
  let ξ := actualDualAxialIdentification a
  have h0 : ξ (B-C) = 0 := by rw [map_sub,h ξ,sub_self]
  have he : actualAxialIdentification a = B-C := actualAxialIdentification.apply_symm_apply (B-C)
  have hξ : ξ (B-C) = inner ℝ a a := by
    rw [← he]
    exact actualDualAxialIdentification_eval a a
  have ha : a = 0 := inner_self_eq_zero.mp (hξ.symm.trans h0)
  apply sub_eq_zero.mp
  rw [← he,ha,map_zero]

/-- The actual native diagonal orbit derivative at the actual group identity
is injective at each true shifted zero over a nonzero orbit. This follows
from the actual moment being regular, its true Hamilton identity and the
nondegeneracy of evaluation, not from setwise freeness. -/
theorem actualShiftLevelOrbitDerivative_injective_at_zero
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x)
    (hz : actualNativeShiftMoment z = 0) :
    Injective (actualShiftLevelOrbitDerivative A z 1) := by
  let D := actualNativeShiftDifferential A z
  have hD : Surjective D := actualNativeShiftMoment_zero_regular A z hz
  intro B C he
  apply skew_separated_by_actual_dual
  intro ξ
  obtain ⟨v,hv⟩ := hD ξ
  have hB := actualShiftLevelOrbitDerivative_true_dual_pair A z B v
  have hC := actualShiftLevelOrbitDerivative_true_dual_pair A z C v
  have hV : actualNativeShiftDifferential A z v = ξ := hv
  rw [hV] at hB hC
  have h := congrArg (fun w : VShift => actualNativeShiftForm A z ![w,v]) he
  exact hB.symm.trans (h.trans hC)

private theorem nativeShiftAction_identity_value (z : ActualShiftSpace x) :
    actualNativeShiftAction (1 : G) z = z := by
  letI := actualOrbitMulAction x
  refine Prod.ext (nativeCotangentRotation_one z.1) ?_
  change (1 : G) • z.2 = z.2
  exact one_smul G z.2

variable {q : NativeCotangent} {hq : 0 < actualAngularRadiusSquare q}
local notation "KLevel" => (ActualAngularRadiusKernel q)

/-- The actual restricted orbit in the genuine local zero coordinates has
injective native derivative at the original group identity. -/
theorem actualShiftLevelLocalOrbitDerivative_injective_at_identity
    (A : NativeSO3CoadjointSpherePatch x hx) (B : ActualAngularRadiusRegularChart q hq)
    (g : G) (hb : actualAngularRadiusSquare q = inner ℝ x x) (u : KLevel)
    (hu : u ∈ actualShiftedSliceWindow A B g) :
    Injective (actualShiftLevelLocalOrbitDerivative A B B g g (1 : G) u) := by
  let z := actualShiftedSliceInclusion A B g u
  have hz : actualNativeShiftMoment z = 0 :=
    actualShiftedSliceInclusion_zero A B g hb u hu
  have hd : ((1 : G),u) ∈ actualShiftLevelActionDomain A B B g g := by
    refine ⟨hu,?_⟩
    change actualNativeShiftAction (1 : G) z ∈ (actualNativeShiftedZeroChart A B g).source
    rw [nativeShiftAction_identity_value]
    exact actualShiftedSliceInclusion_source A B g u hu
  have hFact := actualShiftLevelOrbitDerivative_factor A B B g g (1 : G) hb hb u hd
  intro a b hab
  apply actualShiftLevelOrbitDerivative_injective_at_zero A z hz
  change actualShiftLevelOrbitDerivative A (actualShiftedSliceInclusion A B g u) 1 a =
    actualShiftLevelOrbitDerivative A (actualShiftedSliceInclusion A B g u) 1 b
  rw [hFact]
  exact congrArg (fun v : KLevel =>
    actualShiftedSliceDerivative A B g (actualShiftLevelLocalAction A B B g g (1,u)) v) hab

#print axioms actualNativeShiftDifferential_evaluate
#print axioms actualShiftLevelOrbitDerivative_true_dual_pair
#print axioms actualShiftLevelOrbitDerivative_injective_at_zero
#print axioms actualShiftLevelLocalOrbitDerivative_injective_at_identity

end CannasHarness.Chapter24ActualSO3NativeShiftOrbitImmersionJet
