import CannasHarness.Chapter24ActualSO3NativeShiftTangentQuotient

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 95000

noncomputable section
open Function Matrix
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator Topology

namespace AuditCannasCh24ActualSO3NativeShiftTangentQuotient

open CannasHarness Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentExterior Chapter24ActualSO3CoadjointNormalPlane
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3CoadjointRotatedAtlas
  Chapter24ActualSO3SmoothKks Chapter24ActualSO3ShiftedProduct Chapter24ActualSO3NativeShiftRegular
  Chapter24ActualSO3NativeShiftLevelAction Chapter24ActualSO3NativeShiftRadical
  Chapter24ActualSO3NativeShiftTangentQuotient

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

variable {x : Position} {hx : x ≠ 0}

local instance rawKernelNormed (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x) :
    NormedAddCommGroup (ActualShiftLevelKernel A z) :=
  Submodule.normedAddCommGroup (actualNativeShiftDifferential A z).ker
local instance rawKernelSpace (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x) :
    NormedSpace ℝ (ActualShiftLevelKernel A z) :=
  Submodule.normedSpace (actualNativeShiftDifferential A z).ker
local instance rawClosed (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftSpace x)
    (hz : actualNativeShiftMoment z = 0) :
    IsClosed ((actualShiftLevelOrbitInTangent A z hz).range : Set (ActualShiftLevelKernel A z)) :=
  Submodule.closed_of_finiteDimensional _

theorem literal_actual_tangent_quotient_denominator
    (x : Position) (hx : x ≠ 0) (A : NativeSO3CoadjointSpherePatch x hx)
    (q : NativeCotangent) (p : ActualAxialOrbit x) (hz : actualNativeShiftMoment (q,p) = 0) :
    letI := actualCoadjointRotatedChartedSpace A
    let IS := ModelWithCorners.prod (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
      (𝓘(ℝ,OrthogonalPlane x))
    let D : ActualShiftTangent x →L[ℝ] NativeSkewDual :=
      mfderiv IS (𝓘(ℝ,NativeSkewDual)) (@actualNativeShiftMoment x) (q,p)
    let J : Skew →L[ℝ] ActualShiftTangent x :=
      mfderiv (𝓘(ℝ,Skew)) IS (fun g : G => actualNativeShiftAction g (q,p)) 1
    (actualShiftLevelOrbitInTangent A (q,p) hz).range.map D.ker.subtype =
      J.toLinearMap.range := by
  let z : ActualShiftSpace x := (q,p)
  let D := actualNativeShiftDifferential A z
  let J := actualShiftLevelOrbitDerivative A z 1
  change (actualShiftLevelOrbitInTangent A z hz).range.map D.ker.subtype = J.toLinearMap.range
  rw [actualShiftLevelOrbitInTangent_range_eq_radical A z hz]
  exact actualShiftLevelRadical_ambient_eq_orbit_range A z hz

theorem literal_signed_two_form_on_the_actual_shifted_tangent_quotient
    (x : Position) (hx : x ≠ 0) (A : NativeSO3CoadjointSpherePatch x hx)
    (q : NativeCotangent) (p : ActualAxialOrbit x) (hz : actualNativeShiftMoment (q,p) = 0) :
    let z : ActualShiftSpace x := (q,p)
    Module.finrank ℝ (ActualShiftReducedTangent A z hz) = 2 ∧
    ∃! F : (ActualShiftReducedTangent A z hz) [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ v w : ActualShiftLevelKernel A z,
        F ![(actualShiftLevelOrbitInTangent A z hz).range.mkQ v,
           (actualShiftLevelOrbitInTangent A z hz).range.mkQ w] =
        nativeCanonicalTwo q ![v.val.1,w.val.1] - actualNativeOrbitKks A p ![v.val.2,w.val.2]) ∧
      (∀ a : ActualShiftReducedTangent A z hz,
        (∀ b : ActualShiftReducedTangent A z hz, F ![a,b] = 0) → a = 0) := by
  let z : ActualShiftSpace x := (q,p)
  refine ⟨actualShiftReducedTangent_finrank_two A z hz,
    actualShiftReducedTangentForm A z hz,⟨?_,actualShiftReducedTangentForm_nondegenerate A z hz⟩,?_⟩
  · intro v w
    exact (actualShiftReducedTangentForm_mkQ A z hz v w).trans
      ((actualShiftLevelRestrictedForm_eval A z v w).trans (actualNativeShiftForm_eval A z _ _))
  · intro F hF
    apply actualShiftReducedTangentForm_unique A z hz F
    intro v w
    exact (hF.1 v w).trans
      ((actualShiftLevelRestrictedForm_eval A z v w).trans (actualNativeShiftForm_eval A z _ _)).symm

#print axioms literal_actual_tangent_quotient_denominator
#print axioms literal_signed_two_form_on_the_actual_shifted_tangent_quotient

end AuditCannasCh24ActualSO3NativeShiftTangentQuotient
