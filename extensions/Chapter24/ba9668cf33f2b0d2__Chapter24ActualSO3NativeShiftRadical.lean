import CannasHarness.Chapter24ActualSO3NativeShiftOrbitImmersionJet
import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-! Cannas da Silva §24.4 (printed p. 150; PDF p. 158:b002).
The radical of the actual signed product form on the genuine shifted-zero
tangent kernel. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000

noncomputable section
open Set Function Matrix
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator Topology

namespace CannasHarness.Chapter24ActualSO3NativeShiftRadical

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentExterior Chapter22ActualSO3AxialRiesz
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3ShiftedProduct
  Chapter24ActualSO3AngularRadiusRegular Chapter24ActualSO3AngularRadiusLevelChart
  Chapter24ActualSO3NativeShiftedZeroChart Chapter24ActualSO3NativeShiftRegular
  Chapter24ActualSO3NativeShiftLevelInclusion Chapter24ActualSO3NativeShiftLevelAction
  Chapter24ActualSO3NativeShiftOrbitImmersionJet

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

private def actualTwoFlat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (aform : E [⋀^Fin 2]→L[ℝ] ℝ) : E →L[ℝ] (E →L[ℝ] ℝ) :=
  let F : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
      (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  F.comp (ContinuousAlternatingMap.curryLeft (n := 1) aform)

private theorem actualTwoFlat_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (aform : E [⋀^Fin 2]→L[ℝ] ℝ) (v w : E) :
    actualTwoFlat aform v w = aform ![v,w] := by
  change aform (Matrix.vecCons v (fun _ : Fin 1 => w)) = aform ![v,w]
  apply congrArg aform
  funext i
  fin_cases i <;> rfl

variable {x : Position} {hx : x ≠ 0}
local notation "VShift" => (ActualShiftTangent x)

/-- The kernel of the true native shifted differential. By the actual
local inclusion theorem, this is the native tangent to the zero level. -/
abbrev ActualShiftLevelKernel (A : NativeSO3CoadjointSpherePatch x hx)
    (z : ActualShiftSpace x) := (actualNativeShiftDifferential A z).ker

local instance shiftKernelNormed (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x) :
    NormedAddCommGroup (ActualShiftLevelKernel A z) :=
  Submodule.normedAddCommGroup (actualNativeShiftDifferential A z).ker
local instance shiftKernelSpace (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x) :
    NormedSpace ℝ (ActualShiftLevelKernel A z) :=
  Submodule.normedSpace (actualNativeShiftDifferential A z).ker

/-- Restrict exactly the original signed native product two-form to the
actual differential kernel. -/
def actualShiftLevelRestrictedForm (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x) :
    ActualShiftLevelKernel A z [⋀^Fin 2]→L[ℝ] ℝ :=
  (actualNativeShiftForm A z).compContinuousLinearMap (actualNativeShiftDifferential A z).ker.subtypeL

theorem actualShiftLevelRestrictedForm_eval
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x)
    (v w : ActualShiftLevelKernel A z) :
    actualShiftLevelRestrictedForm A z ![v,w] =
      actualNativeShiftForm A z ![(v : VShift),(w : VShift)] := by
  unfold actualShiftLevelRestrictedForm
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  apply congrArg (actualNativeShiftForm A z)
  funext i
  fin_cases i <;> rfl

/-- The literal radical submodule of the actual restricted native form. -/
def actualShiftLevelRadical (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x) :
    Submodule ℝ (ActualShiftLevelKernel A z) :=
  (actualTwoFlat (actualShiftLevelRestrictedForm A z)).ker

theorem actualShiftLevelRadical_mem_iff
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x)
    (v : ActualShiftLevelKernel A z) :
    v ∈ actualShiftLevelRadical A z ↔
      ∀ w : ActualShiftLevelKernel A z, actualShiftLevelRestrictedForm A z ![v,w] = 0 := by
  change actualTwoFlat (actualShiftLevelRestrictedForm A z) v = 0 ↔ _
  constructor
  · intro h w
    rw [← actualTwoFlat_apply,h]
    rfl
  · intro h
    apply ContinuousLinearMap.ext
    intro w
    rw [actualTwoFlat_apply,h w]
    rfl

private theorem actualShiftProductFlat_injective
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x) :
    Injective (actualTwoFlat (actualNativeShiftForm A z)) := by
  let L := actualTwoFlat (actualNativeShiftForm A z)
  intro v w h
  apply sub_eq_zero.mp
  apply actualNativeShiftForm_nondegenerate A z
  intro u
  have hD : L (v-w) = 0 := by rw [map_sub,h,sub_self]
  have hU := congrArg (fun F : VShift →L[ℝ] ℝ => F u) hD
  exact (actualTwoFlat_apply (actualNativeShiftForm A z) (v-w) u).symm.trans hU

/-- Recover an original skew tangent from a real continuous functional
on its literal native dual using the calibrated axial/Riesz identification. -/
private theorem nativeDualFunctional_evaluation (F : NativeSkewDual →L[ℝ] ℝ) :
    ∃ B : Skew, ∀ ξ : NativeSkewDual, F ξ = ξ B := by
  let R := actualDualAxialIdentification
  let ρ : Cov := F.comp R.toContinuousLinearMap
  let a := rieszVector ρ
  refine ⟨actualAxialIdentification a,?_⟩
  intro ξ
  let p := R.symm ξ
  have hp : R p = ξ := R.apply_symm_apply ξ
  calc
    F ξ = F (R p) := congrArg F hp.symm
    _ = ρ p := rfl
    _ = rieszCovector a p :=
      congrArg (fun L : Cov => L p) (rieszCovector_vector ρ).symm
    _ = rieszCovector p a := by
      change inner ℝ a p = inner ℝ p a
      exact real_inner_comm _ _
    _ = R p (actualAxialIdentification a) := (actualDualAxialIdentification_eval p a).symm
    _ = ξ (actualAxialIdentification a) :=
      congrArg (fun η : NativeSkewDual => η (actualAxialIdentification a)) hp

#print axioms actualShiftLevelRestrictedForm_eval
#print axioms actualShiftLevelRadical_mem_iff
#print axioms actualShiftProductFlat_injective
#print axioms nativeDualFunctional_evaluation


private theorem functional_factors_through_split {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : E →L[ℝ] NativeSkewDual) (S : NativeSkewDual →L[ℝ] E)
    (hS : RightInverse S D) (F : E →L[ℝ] ℝ)
    (hF : ∀ v ∈ D.ker, F v = 0) (w : E) :
    F w = (F.comp S) (D w) := by
  have hk : w - S (D w) ∈ D.ker := by
    change D (w - S (D w)) = 0
    rw [map_sub,hS,sub_self]
  have h := hF (w - S (D w)) hk
  rw [map_sub] at h
  exact sub_eq_zero.mp h

private theorem originalShiftGenerator_mem_actualKernel
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x)
    (hz : actualNativeShiftMoment z = 0) (X : Skew) :
    actualShiftLevelOrbitDerivative A z 1 X ∈ (actualNativeShiftDifferential A z).ker := by
  obtain ⟨q,p⟩ := z
  let hq := actualAngularRadiusSquare_pos_of_shift_zero hx q p hz
  let g := actualOrbitRepresentative p
  obtain ⟨B⟩ := actualAngularRadius_exists_regular_chart q hq
  obtain ⟨hWin,hIn⟩ := actualShiftedSliceInclusion_center A B p hz
  have hR := (actualNativeShiftedZeroChart_center A B p hz).2.2
  have h := actualShiftLevelInfinitesimalGenerator_mem_kernel A B g hR 0 hWin X
  rwa [hIn] at h

/-- A vector in the actual tangent kernel is in the radical of the
literal restricted form exactly when it is an actual infinitesimal
orbit direction. The reverse inclusion uses the true split differential,
actual dual evaluation, and the actual signed ambient nondegeneracy. -/
theorem actualShiftLevelRadical_iff_orbit_generator
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x)
    (hz : actualNativeShiftMoment z = 0) (v : ActualShiftLevelKernel A z) :
    v ∈ actualShiftLevelRadical A z ↔
      ∃ B : Skew, actualShiftLevelOrbitDerivative A z 1 B = (v : VShift) := by
  let D := actualNativeShiftDifferential A z
  let J := actualShiftLevelOrbitDerivative A z 1
  let sform := actualNativeShiftForm A z
  constructor
  · intro hv
    let F := actualTwoFlat sform (v : VShift)
    have hF : ∀ w ∈ D.ker, F w = 0 := by
      intro w hw
      let k : ActualShiftLevelKernel A z := ⟨w,hw⟩
      have hk := (actualShiftLevelRadical_mem_iff A z v).mp hv k
      exact (actualTwoFlat_apply sform (v : VShift) w).trans
        ((actualShiftLevelRestrictedForm_eval A z v k).symm.trans hk)
    obtain ⟨S,hS,_⟩ := actualNativeShiftDifferential_exists_supported_rightInverse A z hz
    obtain ⟨B,hB⟩ := nativeDualFunctional_evaluation (F.comp S)
    have hEq : F = actualTwoFlat sform (J B) := by
      apply ContinuousLinearMap.ext
      intro w
      calc
        F w = (F.comp S) (D w) := functional_factors_through_split D S hS F hF w
        _ = D w B := hB (D w)
        _ = sform ![J B,w] := (actualShiftLevelOrbitDerivative_true_dual_pair A z B w).symm
        _ = actualTwoFlat sform (J B) w := (actualTwoFlat_apply sform (J B) w).symm
    exact ⟨B,(actualShiftProductFlat_injective A z hEq).symm⟩
  · rintro ⟨B,hB⟩
    apply (actualShiftLevelRadical_mem_iff A z v).mpr
    intro w
    rw [actualShiftLevelRestrictedForm_eval,← hB,actualShiftLevelOrbitDerivative_true_dual_pair]
    have hw : actualNativeShiftDifferential A z (w : VShift) = 0 := w.property
    rw [hw]
    rfl

/-- The radical of the actual restricted signed product form, included
into the native ambient tangent, is exactly the linear range of the
original diagonal orbit derivative. This is a pointwise level result. -/
theorem actualShiftLevelRadical_ambient_eq_orbit_range
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x)
    (hz : actualNativeShiftMoment z = 0) :
    (actualShiftLevelRadical A z).map (actualNativeShiftDifferential A z).ker.subtype =
      (actualShiftLevelOrbitDerivative A z 1).toLinearMap.range := by
  ext w
  constructor
  · rintro ⟨v,hv,hw⟩
    obtain ⟨B,hB⟩ := (actualShiftLevelRadical_iff_orbit_generator A z hz v).mp hv
    exact ⟨B,hB.trans hw⟩
  · rintro ⟨B,rfl⟩
    let v : ActualShiftLevelKernel A z :=
      ⟨actualShiftLevelOrbitDerivative A z 1 B,originalShiftGenerator_mem_actualKernel A z hz B⟩
    exact ⟨v,(actualShiftLevelRadical_iff_orbit_generator A z hz v).mpr ⟨B,rfl⟩,rfl⟩

#print axioms actualShiftLevelRadical_iff_orbit_generator
#print axioms actualShiftLevelRadical_ambient_eq_orbit_range

end CannasHarness.Chapter24ActualSO3NativeShiftRadical
