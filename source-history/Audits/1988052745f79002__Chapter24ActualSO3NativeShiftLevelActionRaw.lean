import CannasHarness.Chapter24ActualSO3NativeShiftLevelAction

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator Topology

namespace AuditCannasCh24ShiftLevelAction

open CannasHarness Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3ShiftedProduct
  Chapter24ActualSO3AngularRadiusRegular Chapter24ActualSO3AngularRadiusLevelChart
  Chapter24ActualSO3NativeShiftedZeroChart Chapter24ActualSO3NativeShiftRegular
  Chapter24ActualSO3NativeShiftLevelInclusion Chapter24ActualSO3NativeShiftLevelAction

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

local instance rawLevelActionKernelNormed (w : NativeCotangent) :
    NormedAddCommGroup (ActualAngularRadiusKernel w) :=
  Submodule.normedAddCommGroup (actualAngularRadiusDifferential w).ker
local instance rawLevelActionKernelSpace (w : NativeCotangent) :
    NormedSpace ℝ (ActualAngularRadiusKernel w) :=
  Submodule.normedSpace (actualAngularRadiusDifferential w).ker

theorem literal_open_local_action_intertwines_original_diagonal
    (x : Position) (hx : x ≠ 0) (A : NativeSO3CoadjointSpherePatch x hx)
    (q r : NativeCotangent) (hq : 0 < actualAngularRadiusSquare q)
    (hr : 0 < actualAngularRadiusSquare r)
    (B : ActualAngularRadiusRegularChart q hq) (C : ActualAngularRadiusRegularChart r hr)
    (g k : G) (hb : actualAngularRadiusSquare q = inner ℝ x x)
    (hc : actualAngularRadiusSquare r = inner ℝ x x) :
    let U := {s : G × ActualAngularRadiusKernel q |
      s.2 ∈ actualShiftedSliceWindow A B g ∧
      actualNativeShiftAction s.1 (actualShiftedSliceInclusion A B g s.2) ∈
        (actualNativeShiftedZeroChart A C k).source}
    IsOpen U ∧
      ContMDiffOn (ModelWithCorners.prod (𝓘(ℝ,Skew)) (𝓘(ℝ,ActualAngularRadiusKernel q)))
        (𝓘(ℝ,ActualAngularRadiusKernel r)) ∞ (actualShiftLevelLocalAction A B C g k) U ∧
      (∀ s ∈ U, actualShiftLevelLocalAction A B C g k s ∈ actualShiftedSliceWindow A C k ∧
        actualShiftedSliceInclusion A C k (actualShiftLevelLocalAction A B C g k s) =
          actualNativeShiftAction s.1 (actualShiftedSliceInclusion A B g s.2)) := by
  refine ⟨actualShiftLevelActionDomain_open A B C g k,
    actualShiftLevelLocalAction_smooth A B C g k,?_⟩
  exact fun s hs => actualShiftLevelLocalAction_lands_and_intertwines A B C g k hb hc s hs

theorem literal_original_diagonal_infinitesimal_generator_in_level_kernel
    (x : Position) (hx : x ≠ 0) (A : NativeSO3CoadjointSpherePatch x hx)
    (q : NativeCotangent) (p : ActualAxialOrbit x)
    (hz : actualNativeShiftMoment (q,p) = 0) (X : Skew) :
    letI := actualCoadjointRotatedChartedSpace A
    (show ActualShiftTangent x from
      mfderiv (𝓘(ℝ,Skew))
        (ModelWithCorners.prod (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
          (𝓘(ℝ,OrthogonalPlane x)))
        (fun j : G => actualNativeShiftAction j (q,p)) 1 X) ∈
      (actualNativeShiftDifferential A (q,p)).ker := by
  letI := actualCoadjointRotatedChartedSpace A
  let hq := actualAngularRadiusSquare_pos_of_shift_zero hx q p hz
  let g := actualOrbitRepresentative p
  obtain ⟨B⟩ := actualAngularRadius_exists_regular_chart q hq
  obtain ⟨hWin,hIn⟩ := actualShiftedSliceInclusion_center A B p hz
  have he : actualAngularRadiusSquare q = inner ℝ x x :=
    (actualNativeShiftedZeroChart_center A B p hz).2.2
  have h := actualShiftLevelInfinitesimalGenerator_mem_kernel A B g he 0 hWin X
  change actualShiftLevelOrbitDerivative A (q,p) 1 X ∈ (actualNativeShiftDifferential A (q,p)).ker
  rwa [hIn] at h

#print axioms literal_open_local_action_intertwines_original_diagonal
#print axioms literal_original_diagonal_infinitesimal_generator_in_level_kernel

end AuditCannasCh24ShiftLevelAction
