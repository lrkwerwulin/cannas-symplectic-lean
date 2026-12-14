import CannasHarness.Chapter24ActualSO3NativeFixedQuotientSmooth

/-! The exact original fixed and shifted orbit quotients and the existing
topological comparison, now in their genuinely smooth radial charts. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarnessAudit.Chapter24ActualSO3NativeFixedQuotientSmoothRaw

open CannasHarness.Chapter22ActualSO3CotangentLift
  CannasHarness.Chapter24ActualSO3CoadjointLocalSphere
  CannasHarness.Chapter24ActualSO3NativeShiftGaugeOrbitTopology
  CannasHarness.Chapter24ActualSO3NativeShiftSmoothQuotient
  CannasHarness.Chapter24ActualSO3NativeFixedCoadjointLevel
  CannasHarness.Chapter24ActualSO3NativeFixedShiftComparison
  CannasHarness.Chapter24ActualSO3NativeFixedLevelAtlas
  CannasHarness.Chapter24ActualSO3NativeFixedQuotientSmooth

theorem raw_original_fixed_shift_comparison_smooth {x : Position} (hx : x ≠ 0)
    (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualSO3NativeFixedLevelChartedSpace hx
    letI := actualSO3NativeFixedQuotientChartedSpace hx
    letI := actualShiftQuotientChartedSpace hx
    let P := ActualSO3NativeFixedLevel x
    let Q := Quotient (actualSO3NativeFixedLevelOrbitRel x)
    let R := Quotient (actualShiftGaugeOrbitRel x)
    let I := 𝓘(ℝ,ℝ × ℝ)
    let E : Q ≃ₜ R := actualSO3NativeFixedShiftHomeomorph hx
    let π : P → Q := Quotient.mk''
    let s := actualSO3NativeFixedQuotientSection hx
    ContMDiff 𝓘(ℝ,Position) I ∞ π ∧ ContMDiff I 𝓘(ℝ,Position) ∞ s ∧
      RightInverse s π ∧ ContMDiff I I ∞ E ∧ ContMDiff I I ∞ E.symm ∧
      (actualSO3NativeFixedShiftDiffeomorph hx).toEquiv = E.toEquiv :=
  ⟨actualSO3NativeFixedQuotientProjection_smooth A,actualSO3NativeFixedQuotientSection_smooth A,
    actualSO3NativeFixedQuotientSection_rightInverse hx,actualSO3NativeFixedShiftHomeomorph_smooth hx,
    actualSO3NativeFixedShiftHomeomorph_inverse_smooth hx,rfl⟩

#print axioms raw_original_fixed_shift_comparison_smooth

end CannasHarnessAudit.Chapter24ActualSO3NativeFixedQuotientSmoothRaw
