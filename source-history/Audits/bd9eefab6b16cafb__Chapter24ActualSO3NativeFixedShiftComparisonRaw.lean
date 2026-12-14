import CannasHarness.Chapter24ActualSO3NativeFixedShiftComparison

/-! RAW: literal fixed angular value, coadjoint stabilizer, and true
representative-level forward and inverse formulas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarnessAudit.Chapter24ActualSO3NativeFixedShiftComparisonRaw

open CannasHarness.Chapter22ActualSO3GramIdentityChart
  CannasHarness.Chapter22ActualSO3GramAdjoint CannasHarness.Chapter22ActualSO3CotangentLift
  CannasHarness.Chapter22ActualSO3CoadjointAngular CannasHarness.Chapter22ActualSO3AxialRiesz
  CannasHarness.Chapter24ActualSO3CoadjointRotatedAtlas
  CannasHarness.Chapter24ActualSO3ShiftedProduct CannasHarness.Chapter24ActualSO3NativeShiftFree
  CannasHarness.Chapter24ActualSO3NativeShiftGaugeOrbitTopology
  CannasHarness.Chapter24ActualSO3NativeFixedCoadjointLevel
  CannasHarness.Chapter24ActualSO3NativeFixedShiftComparison

theorem raw_original_fixed_dual_stabilizer {x : Position}
    (g : CannasHarness.Chapter22ActualSO3GramIdentityChart.SO3)
    (q : {p : NativeCotangent // actualSO3AngularDual p = actualDualAxialIdentification x}) :
    (g ∈ actualSO3NativeValueStabilizer x ↔
      actualSO3Coadjoint g (actualDualAxialIdentification x) = actualDualAxialIdentification x) ∧
      (actualSO3NativeFixedLevelEmbed x q).val = (q.val,actualOrbitBase x) ∧
      actualNativeShiftMoment (q.val,actualOrbitBase x) = 0 :=
  ⟨actualSO3NativeValueStabilizer_iff x g,actualSO3NativeFixedLevelEmbed_value x q,
    (actualSO3NativeFixedLevelEmbed x q).property⟩

theorem raw_original_fixed_stabilizer_comparison {x : Position} (hx : x ≠ 0)
    (q : {p : NativeCotangent // actualSO3AngularDual p = actualDualAxialIdentification x})
    (z : ActualShiftedZero x) (g : CannasHarness.Chapter22ActualSO3GramIdentityChart.SO3)
    (hg : actualOrbitRotation x g (actualOrbitBase x) = z.val.2) :
    let E : Quotient (actualSO3NativeFixedLevelOrbitRel x) ≃ₜ
        Quotient (actualShiftGaugeOrbitRel x) := actualSO3NativeFixedShiftHomeomorph hx
    E (Quotient.mk'' q) = Quotient.mk'' (actualSO3NativeFixedLevelEmbed x q) ∧
      actualSO3AngularDual (nativeCotangentRotation g⁻¹ z.val.1) = actualDualAxialIdentification x ∧
      E.symm (Quotient.mk'' z) = Quotient.mk'' (actualSO3NativeRecenteredPoint x z g hg) ∧
      (actualSO3NativeRecenteredPoint x z g hg).val = nativeCotangentRotation g⁻¹ z.val.1 :=
  ⟨actualSO3NativeFixedShiftHomeomorph_mk hx q,(actualSO3NativeRecenteredPoint x z g hg).property,
    actualSO3NativeFixedShiftHomeomorph_inverse_mk hx z g hg,
    actualSO3NativeRecenteredPoint_value x z g hg⟩

#print axioms raw_original_fixed_dual_stabilizer
#print axioms raw_original_fixed_stabilizer_comparison

end CannasHarnessAudit.Chapter24ActualSO3NativeFixedShiftComparisonRaw
