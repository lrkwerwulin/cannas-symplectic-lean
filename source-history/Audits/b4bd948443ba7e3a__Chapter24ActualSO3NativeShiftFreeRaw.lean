import CannasHarness.Chapter24ActualSO3NativeShiftFree

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace AuditCannasCh24NativeSO3ShiftFree

open CannasHarness Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3CotangentLift
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3ShiftedProduct Chapter24ActualSO3NativeShiftFree

theorem literal_diagonal_freeness_and_injective_orbit_at_any_shifted_zero
    (x : Position) (hx : x ≠ 0) (q : NativeCotangent) (p : ActualAxialOrbit x)
    (hz : actualNativeShiftMoment (q,p) = 0) :
    (∀ g : G, actualNativeShiftAction g (q,p) = (q,p) → g = 1) ∧
      Injective (fun g : G => actualNativeShiftAction g (q,p)) := by
  refine ⟨fun g hg => actualNativeShiftAction_zero_fixed_eq_one hx g (q,p) hz hg,?_⟩
  letI := actualShiftedZeroMulAction x
  let z : ActualShiftedZero x := ⟨(q,p),hz⟩
  intro g h he
  apply actualShiftedZero_orbitMap_injective hx z
  exact Subtype.ext he

#print axioms literal_diagonal_freeness_and_injective_orbit_at_any_shifted_zero

end AuditCannasCh24NativeSO3ShiftFree
