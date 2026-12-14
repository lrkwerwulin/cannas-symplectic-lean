import CannasHarness.Chapter24ActualSO3NativeShiftProper

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator Topology

namespace AuditCannasCh24ActualSO3NativeShiftProper

open CannasHarness Chapter22ActualSO3CotangentLift Chapter24ActualSO3CoadjointNormalPlane
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3ShiftedProduct
  Chapter24ActualSO3NativeShiftFree Chapter24ActualSO3NativeShiftProper

theorem literal_actual_zero_action_pair_proper_given_original_SO3_compactness
    (x : Position) (hx : x ≠ 0) (A : NativeSO3CoadjointSpherePatch x hx)
    (hGCompact : CompactSpace G) :
    letI := actualShiftedZeroMulAction x
    let f : G × ActualShiftedZero x → ActualShiftedZero x × ActualShiftedZero x :=
      fun s => (s.1 • s.2,s.2)
    IsProperMap f ∧
      (∀ s, (f s).1.val = actualNativeShiftAction s.1 s.2.val ∧ (f s).2 = s.2) ∧
      (∀ K : Set (ActualShiftedZero x × ActualShiftedZero x),
        IsCompact K → IsCompact (f ⁻¹' K)) := by
  letI := actualShiftedZeroMulAction x
  have h := actualShiftedZeroAction_pair_proper hGCompact A
  exact ⟨h,fun _ => ⟨rfl,rfl⟩,fun _ hK => h.isCompact_preimage hK⟩

#print axioms literal_actual_zero_action_pair_proper_given_original_SO3_compactness

end AuditCannasCh24ActualSO3NativeShiftProper
