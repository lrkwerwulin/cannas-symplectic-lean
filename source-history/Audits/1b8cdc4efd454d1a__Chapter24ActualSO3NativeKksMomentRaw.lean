import CannasHarness.Chapter24ActualSO3NativeKksMoment

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Matrix
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator Topology

namespace AuditCannasCh24ActualSO3NativeKksMoment
open CannasHarness Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift Chapter22ActualSO3AxialRiesz
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3CoadjointOrbitAction
  Chapter24ActualSO3SmoothKks Chapter24ActualSO3NativeKksMoment

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

theorem literal_ambient_dual_inclusion_and_positive_kks_pair
    (x : Position) (hx : x ≠ 0) (A : NativeSO3CoadjointSpherePatch x hx)
    (B : Skew) (p : ActualAxialOrbit x) (v : OrthogonalPlane x) (g : G) :
    letI := actualCoadjointRotatedChartedSpace A
    actualNativeOrbitKks A p ![mfderiv 𝓘(ℝ,Skew) 𝓘(ℝ,OrthogonalPlane x)
      (fun h : G => actualOrbitRotation x h p) 1 B,v] =
      mfderiv 𝓘(ℝ,OrthogonalPlane x) 𝓘(ℝ,ℝ)
        (fun q : ActualAxialOrbit x => actualDualAxialIdentification q.val B) p v ∧
    actualDualAxialIdentification ((actualOrbitRotation x g) p).val =
      actualSO3Coadjoint g (actualDualAxialIdentification p.val) ∧
    (actualNativeOrbitKks A ((actualOrbitRotation x g) p)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ,OrthogonalPlane x) 𝓘(ℝ,OrthogonalPlane x)
        (actualOrbitRotation x g) p) = actualNativeOrbitKks A p := by
  letI := actualCoadjointRotatedChartedSpace A
  exact ⟨actualOrbitInclusionMoment_Hamilton A B p v,
    actualOrbitInclusionMoment_equivariant g p,actualNativeOrbitKks_preserved A g p⟩

#print axioms literal_ambient_dual_inclusion_and_positive_kks_pair
end AuditCannasCh24ActualSO3NativeKksMoment
