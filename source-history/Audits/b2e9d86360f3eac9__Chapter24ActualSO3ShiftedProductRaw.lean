import CannasHarness.Chapter24ActualSO3ShiftedProduct

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Matrix
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Topology

namespace AuditCannasCh24ActualSO3ShiftedProduct

open CannasHarness Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentExterior Chapter22ActualSO3CoadjointAngular
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3CoadjointOrbitAction
  Chapter24ActualSO3SmoothKks Chapter24ActualSO3NativeKksMoment Chapter24ActualSO3ShiftedProduct

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold
local notation "IC" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))

theorem literal_native_so3_signed_orbit_shift
    (x : Position) (hx : x ≠ 0) (A : NativeSO3CoadjointSpherePatch x hx)
    (B : Skew) (z : NativeCotangent × ActualAxialOrbit x) (v w : W × OrthogonalPlane x) :
    letI := actualCoadjointRotatedChartedSpace A
    actualNativeShiftForm A z ![v,w] =
       nativeCanonicalTwo z.1 ![v.1,w.1] - actualNativeOrbitKks A z.2 ![v.2,w.2] ∧
    actualNativeShiftForm A z ![mfderiv 𝓘(ℝ,Skew)
      (ModelWithCorners.prod IC 𝓘(ℝ,OrthogonalPlane x))
      (fun g : G => (nativeCotangentRotation g z.1,actualOrbitRotation x g z.2)) 1 B,v] =
      mfderiv (ModelWithCorners.prod IC 𝓘(ℝ,OrthogonalPlane x)) 𝓘(ℝ,ℝ)
        (fun q : NativeCotangent × ActualAxialOrbit x =>
          actualSO3AngularDual q.1 B - Chapter22ActualSO3AxialRiesz.actualDualAxialIdentification q.2.val B) z v := by
  letI := actualCoadjointRotatedChartedSpace A
  exact ⟨actualNativeShiftForm_eval A z v w,actualNativeShiftMoment_Hamilton A B z v⟩

#print axioms literal_native_so3_signed_orbit_shift
end AuditCannasCh24ActualSO3ShiftedProduct
