import CannasHarness.Chapter24ActualSO3NativeFixedLevelAtlas

/-! Literal audit of the native fixed-level chart, not the shifted atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarnessAudit.Chapter24ActualSO3NativeFixedLevelAtlasRaw

open CannasHarness.Chapter22ActualSO3CotangentLift
  CannasHarness.Chapter22ActualSO3CotangentExterior
  CannasHarness.Chapter22ActualSO3CoadjointAngular
  CannasHarness.Chapter22ActualSO3AxialRiesz
  CannasHarness.Chapter24ActualSO3NativeFixedCoadjointLevel
  CannasHarness.Chapter24ActualSO3NativeFixedRegularChart
  CannasHarness.Chapter24ActualSO3NativeFixedLevelAtlas

theorem raw_original_fixed_dual_level_has_native_atlas {x : Position} (hx : x ≠ 0)
    (p : {q : NativeCotangent // actualSO3AngularDual q = actualDualAxialIdentification x}) :
    letI : ChartedSpace Position
      {q : NativeCotangent // actualSO3AngularDual q = actualDualAxialIdentification x} :=
    actualSO3NativeFixedLevelChartedSpace hx
    let B := actualSO3NativeFixedNormalAt hx p
    IsManifold (𝓘(ℝ,Position)) ∞ {q : NativeCotangent // actualSO3AngularDual q = actualDualAxialIdentification x} ∧
      (∀ w : W, actualSO3AngularDual (cotPack w) = actualDualAxialIdentification x ↔ (B.chart w).1 = 0) ∧
      (chartAt Position p).source = (cotCoords ∘ Subtype.val) ⁻¹' B.chart.source := by
  letI : ChartedSpace Position
      {q : NativeCotangent // actualSO3AngularDual q = actualDualAxialIdentification x} :=
    actualSO3NativeFixedLevelChartedSpace hx
  let B := actualSO3NativeFixedNormalAt hx p
  refine ⟨actualSO3NativeFixedLevel_isManifold hx,actualSO3NativeFixedRegularChart_moment_iff hx p B,?_⟩
  change (actualSO3NativeFixedChart B).source = (cotCoords ∘ Subtype.val) ⁻¹' B.chart.source
  exact actualSO3NativeFixedChart_source B

#print axioms raw_original_fixed_dual_level_has_native_atlas

end CannasHarnessAudit.Chapter24ActualSO3NativeFixedLevelAtlasRaw
