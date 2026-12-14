import CannasHarness.Chapter24ActualSO3CoadjointOrbitAction

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Matrix
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator Topology

namespace AuditCannasCh24ActualSO3CoadjointOrbitAction

open CannasHarness Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift Chapter22ActualSO3AxialRiesz Chapter22ActualSO3CotangentJoint
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3CoadjointOrbitAction

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

theorem literal_coadjoint_action_on_whole_actual_rotated_atlas
    (x : Position) (hx : x ≠ 0) (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualCoadjointRotatedChartedSpace A
    ContMDiff (ModelWithCorners.prod 𝓘(ℝ,Skew) 𝓘(ℝ,OrthogonalPlane x)) 𝓘(ℝ,OrthogonalPlane x) ∞
      (fun p : G × ActualAxialOrbit x => actualOrbitRotation x p.1 p.2) ∧
    ∀ (p : ActualAxialOrbit x) (a : Position),
      mfderiv 𝓘(ℝ,OrthogonalPlane x) 𝓘(ℝ,Position)
        (Subtype.val : ActualAxialOrbit x → Position) p
        (mfderiv 𝓘(ℝ,Skew) 𝓘(ℝ,OrthogonalPlane x)
          (fun g : G => actualOrbitRotation x g p) 1 (bookAxialSkew a)) =
        bookCross a p.val := by
  letI := actualCoadjointRotatedChartedSpace A
  exact ⟨actualOrbitJointAction_smooth A,fun p a => actualOrbitFundamental_under_inclusion A a p⟩

#print axioms literal_coadjoint_action_on_whole_actual_rotated_atlas
end AuditCannasCh24ActualSO3CoadjointOrbitAction
