import CannasHarness.Chapter24ActualSO3NativeShiftSmoothQuotient

/-! Statement-level audit of the original orbit quotient, chart and split differential. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Function Set Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarnessAudit.Chapter24ActualSO3NativeShiftSmoothQuotientRaw

open CannasHarness.Chapter22ActualSO3GramAtlas
  CannasHarness.Chapter22ActualSO3CotangentLift
  CannasHarness.Chapter24ActualSO3CoadjointLocalSphere
  CannasHarness.Chapter24ActualSO3NativeShiftFree
  CannasHarness.Chapter24ActualSO3NativeShiftGaugeFrame
  CannasHarness.Chapter24ActualSO3NativeShiftGaugeCoordinates
  CannasHarness.Chapter24ActualSO3NativeShiftGaugeOrbitTopology
  CannasHarness.Chapter24ActualSO3NativeShiftLevelAtlas
  CannasHarness.Chapter24ActualSO3NativeShiftSmoothQuotient

theorem raw_native_so3_orbit_chart_and_projection {x : Position} (hx : x ≠ 0)
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftedZero x) :
    letI := actualShiftLevelChartedSpace A
    letI := actualShiftQuotientChartedSpace hx
    let Q := Quotient (actualShiftGaugeOrbitRel x)
    let p : ActualShiftedZero x → Q := Quotient.mk''
    IsManifold (𝓘(ℝ,ℝ × ℝ)) ∞ Q ∧
      (chartAt (ℝ × ℝ) (p z)).source = univ ∧
      (chartAt (ℝ × ℝ) (p z)).target = {t : ℝ × ℝ | 0 < t.1} ∧
      chartAt (ℝ × ℝ) (p z) (p z) = (actualShiftGaugeRadius z,actualShiftGaugeRadialCovector z) ∧
      ContMDiff (𝓘(ℝ,ActualShiftLevelModel)) (𝓘(ℝ,ℝ × ℝ)) ∞ p ∧
      Surjective (mfderiv (𝓘(ℝ,ActualShiftLevelModel)) (𝓘(ℝ,ℝ × ℝ)) p z) := by
  letI := actualShiftLevelChartedSpace A
  letI := actualShiftQuotientChartedSpace hx
  let p := actualShiftQuotientProjection x
  obtain ⟨hSource,hTarget,hCoords⟩ := actualShiftQuotient_chartAt hx (p z)
  exact ⟨actualShiftQuotient_isManifold hx,hSource,hTarget,
    (congrFun hCoords (p z)).trans (actualShiftQuotientProjection_coordinates hx z),
    actualShiftQuotientProjection_smooth A,actualShiftQuotientProjection_mfderiv_surjective A z⟩

#print axioms raw_native_so3_orbit_chart_and_projection

end CannasHarnessAudit.Chapter24ActualSO3NativeShiftSmoothQuotientRaw
