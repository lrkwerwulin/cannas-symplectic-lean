import CannasHarness.Chapter24ActualSO3NativeShiftSectionDescent

/-! Native statement-level audit of the genuinely fixed rotation and the
pullback of the fixed-section tensor on the literal orbit quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarnessAudit.Chapter24ActualSO3NativeShiftSectionDescentRaw

open CannasHarness.Chapter22ActualSO3GramIdentityChart CannasHarness.Chapter22ActualSO3GramAtlas
  CannasHarness.Chapter22ActualSO3CotangentLift CannasHarness.Chapter22ActualSO3CotangentExterior
  CannasHarness.Chapter24ActualSO3CoadjointNormalPlane
  CannasHarness.Chapter24ActualSO3CoadjointLocalSphere
  CannasHarness.Chapter24ActualSO3CoadjointRotatedAtlas
  CannasHarness.Chapter24ActualSO3ShiftedProduct
  CannasHarness.Chapter24ActualSO3NativeShiftFree
  CannasHarness.Chapter24ActualSO3NativeShiftGaugeSection
  CannasHarness.Chapter24ActualSO3NativeShiftLevelAtlas
  CannasHarness.Chapter24ActualSO3NativeShiftGaugeOrbitTopology
  CannasHarness.Chapter24ActualSO3NativeShiftSmoothQuotient
  CannasHarness.Chapter24ActualSO3NativeShiftGlobalInclusion
  CannasHarness.Chapter24ActualSO3NativeShiftOrbitKernel
  CannasHarness.Chapter24ActualSO3NativeShiftFormInvariance
  CannasHarness.Chapter24ActualSO3NativeShiftSectionDescent

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

theorem raw_literal_rotation_invariance {x : Position} (hx : x ≠ 0)
    (A : NativeSO3CoadjointSpherePatch x hx)
    (g : CannasHarness.Chapter22ActualSO3GramIdentityChart.SO3) (z : ActualShiftedZero x)
    (u v : ActualShiftLevelModel) :
    letI := actualCoadjointRotatedChartedSpace A
    letI := actualShiftLevelChartedSpace A
    letI := actualShiftedZeroMulAction x
    let IL := 𝓘(ℝ,ActualShiftLevelModel)
    let IS := (ModelWithCorners.prod (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
      (𝓘(ℝ,OrthogonalPlane x)))
    let f : ActualShiftedZero x → ActualShiftedZero x := fun w => g • w
    let d := mfderiv IL IL f z
    let D (y : ActualShiftedZero x) :=
      mfderiv IL IS (Subtype.val : ActualShiftedZero x → ActualShiftSpace x) y
    ContMDiff IL IL ∞ f ∧
      actualNativeShiftForm A (f z).val ![D (f z) (d u),D (f z) (d v)] =
        actualNativeShiftForm A z.val ![D z u,D z v] := by
  refine ⟨actualShiftLevelFixedRotation_smooth A g,?_⟩
  let d := actualShiftLevelFixedRotationDerivative A g z
  let y := actualShiftLevelFixedRotation g z
  change actualNativeShiftForm A y.val
      ![actualShiftLevelSubtypeDerivative A y (d u),actualShiftLevelSubtypeDerivative A y (d v)] =
    actualNativeShiftForm A z.val ![actualShiftLevelSubtypeDerivative A z u,
      actualShiftLevelSubtypeDerivative A z v]
  rw [← actualShiftLevelNativeForm_eval,← actualShiftLevelNativeForm_eval]
  exact actualShiftLevelNativeForm_fixedRotation_eval A g z u v

theorem raw_literal_quotient_pullback {x : Position} (hx : x ≠ 0)
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftedZero x) (u v : ActualShiftLevelModel) :
    letI := actualCoadjointRotatedChartedSpace A
    letI := actualShiftLevelChartedSpace A
    letI := actualShiftQuotientChartedSpace hx
    let Q := Quotient (actualShiftGaugeOrbitRel x)
    let π : ActualShiftedZero x → Q := Quotient.mk''
    let s := actualShiftQuotientSectionAtFrame hx (actualShiftGaugeFixedFrame hx)
    let IL := 𝓘(ℝ,ActualShiftLevelModel)
    let IQ := 𝓘(ℝ,ℝ × ℝ)
    let IS := (ModelWithCorners.prod (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
      (𝓘(ℝ,OrthogonalPlane x)))
    let d := mfderiv IL IQ π z
    let a := mfderiv IQ IL s (π z)
    let D (y : ActualShiftedZero x) :=
      mfderiv IL IS (Subtype.val : ActualShiftedZero x → ActualShiftSpace x) y
    actualNativeShiftForm A (s (π z)).val ![D (s (π z)) (a (d u)),D (s (π z)) (a (d v))] =
      actualNativeShiftForm A z.val ![D z u,D z v] := by
  let d := actualShiftQuotientNativeDerivative A z
  let q := actualShiftQuotientProjection x z
  let y := actualShiftQuotientFixedSection hx q
  let a := actualShiftQuotientFixedSectionDerivative A q
  change actualNativeShiftForm A y.val
      ![actualShiftLevelSubtypeDerivative A y (a (d u)),actualShiftLevelSubtypeDerivative A y (a (d v))] =
    actualNativeShiftForm A z.val ![actualShiftLevelSubtypeDerivative A z u,
      actualShiftLevelSubtypeDerivative A z v]
  have h := actualShiftQuotientSectionTensor_pullback_eval A z u v
  change actualShiftQuotientSectionTensor A q ![d u,d v] =
    actualShiftLevelNativeForm A z ![u,v] at h
  rw [actualShiftQuotientSectionTensor,actualAlternatingTwo_pullback_eval,
    actualShiftLevelNativeForm_eval,actualShiftLevelNativeForm_eval] at h
  exact h

#print axioms raw_literal_rotation_invariance
#print axioms raw_literal_quotient_pullback

end CannasHarnessAudit.Chapter24ActualSO3NativeShiftSectionDescentRaw
