import CannasHarness.Chapter24ActualSO3NativeShiftOrbitKernel

/-! Statement-level audit of the true quotient derivative and restricted form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarnessAudit.Chapter24ActualSO3NativeShiftOrbitKernelRaw

open CannasHarness.Chapter22ActualSO3GramIdentityChart CannasHarness.Chapter22ActualSO3GramAtlas
  CannasHarness.Chapter22ActualSO3CotangentLift CannasHarness.Chapter22ActualSO3CotangentExterior
  CannasHarness.Chapter24ActualSO3CoadjointNormalPlane
  CannasHarness.Chapter24ActualSO3CoadjointLocalSphere
  CannasHarness.Chapter24ActualSO3CoadjointRotatedAtlas
  CannasHarness.Chapter24ActualSO3ShiftedProduct
  CannasHarness.Chapter24ActualSO3NativeShiftFree
  CannasHarness.Chapter24ActualSO3NativeShiftLevelAtlas
  CannasHarness.Chapter24ActualSO3NativeShiftGaugeOrbitTopology
  CannasHarness.Chapter24ActualSO3NativeShiftSmoothQuotient
  CannasHarness.Chapter24ActualSO3NativeShiftGlobalInclusion
  CannasHarness.Chapter24ActualSO3NativeShiftOrbitKernel

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

theorem raw_literal_orbit_projection_kernel_and_horizontal {x : Position} (hx : x ≠ 0)
    (A : NativeSO3CoadjointSpherePatch x hx) (z : ActualShiftedZero x) :
    letI := actualCoadjointRotatedChartedSpace A
    letI := actualShiftLevelChartedSpace A
    letI := actualShiftQuotientChartedSpace hx
    letI := actualShiftedZeroMulAction x
    let Q := Quotient (actualShiftGaugeOrbitRel x)
    let π : ActualShiftedZero x → Q := Quotient.mk''
    let IL := 𝓘(ℝ,ActualShiftLevelModel)
    let IS := (ModelWithCorners.prod (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
      (𝓘(ℝ,OrthogonalPlane x)))
    let IQ := 𝓘(ℝ,ℝ × ℝ)
    let dπ := mfderiv IL IQ π z
    let dι := mfderiv IL IS (Subtype.val : ActualShiftedZero x → ActualShiftSpace x) z
    let orbit := fun g : CannasHarness.Chapter22ActualSO3GramIdentityChart.SO3 => g • z
    dπ.ker = (mfderiv (𝓘(ℝ,Skew)) IL orbit 1).toLinearMap.range ∧
      ∀ v : ActualShiftLevelModel, v ∈ dπ.ker ↔
        ∀ w : ActualShiftLevelModel, actualNativeShiftForm A z.val ![dι v,dι w] = 0 := by
  refine ⟨actualShiftQuotientNativeDerivative_ker_eq_orbit A z,?_⟩
  intro v
  change v ∈ (actualShiftQuotientNativeDerivative A z).ker ↔
    ∀ w : ActualShiftLevelModel, actualNativeShiftForm A z.val
      ![actualShiftLevelSubtypeDerivative A z v,actualShiftLevelSubtypeDerivative A z w] = 0
  have h := (actualShiftLevelNativeForm_radical_iff_quotient_kernel A z v).symm
  simpa only [actualShiftLevelNativeForm_eval] using h

#print axioms raw_literal_orbit_projection_kernel_and_horizontal

end CannasHarnessAudit.Chapter24ActualSO3NativeShiftOrbitKernelRaw
