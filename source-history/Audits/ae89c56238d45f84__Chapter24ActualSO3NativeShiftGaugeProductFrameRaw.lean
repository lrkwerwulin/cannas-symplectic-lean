import CannasHarness.Chapter24ActualSO3NativeShiftGaugeFrameSmooth

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

noncomputable section
open Set Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace AuditCannasCh24ActualSO3NativeShiftGaugeProduct

open CannasHarness Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3CotangentLift Chapter24ActualSO3CoadjointNormalPlane
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3AngularRadiusRegular
  Chapter24ActualSO3AngularRadiusLevelChart Chapter24ActualSO3NativeShiftLevelInclusion
  Chapter24ActualSO3NativeShiftFree Chapter24ActualSO3NativeShiftGaugeFrame
  Chapter24ActualSO3NativeShiftGaugeSection Chapter24ActualSO3NativeShiftGaugeProduct
  Chapter24ActualSO3NativeShiftGaugeFrameSmooth

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

local instance rawGaugeKernelNormed (q : NativeCotangent) :
    NormedAddCommGroup (ActualAngularRadiusKernel q) :=
  Submodule.normedAddCommGroup (actualAngularRadiusDifferential q).ker
local instance rawGaugeKernelSpace (q : NativeCotangent) :
    NormedSpace ℝ (ActualAngularRadiusKernel q) :=
  Submodule.normedSpace (actualAngularRadiusDifferential q).ker

theorem literal_actual_gauge_product_equivalence_with_physical_inverse
    (x : Position) (hx : x ≠ 0) :
    letI := actualShiftedZeroMulAction x
    ∃ e : ActualShiftedZero x ≃ G × ({r : ℝ // 0 < r} × ℝ),
      (∀ z : ActualShiftedZero x, (e z).1 = actualShiftGaugeFrame hx z ∧
        (e z).2.1.val = ‖z.val.1.proj‖ ∧
        (e z).2.2 = z.val.1.snd (‖z.val.1.proj‖⁻¹ • z.val.1.proj)) ∧
      (∀ t : G × ({r : ℝ // 0 < r} × ℝ),
        e.symm t = (t.1 * (actualShiftGaugeFixedFrame hx)⁻¹) •
          actualShiftGaugeSection hx t.2.1 t.2.2) :=
  ⟨actualShiftGaugeProductEquiv hx,fun _ => ⟨rfl,rfl,rfl⟩,fun _ => rfl⟩

theorem literal_intrinsic_gram_smoothness_of_the_true_slice_gauge_frame
    (x : Position) (hx : x ≠ 0) (A : NativeSO3CoadjointSpherePatch x hx)
    (q : NativeCotangent) (hq : 0 < actualAngularRadiusSquare q)
    (B : ActualAngularRadiusRegularChart q hq) (g : G)
    (hr : actualAngularRadiusSquare q = inner ℝ x x) :
    ∃ f : ActualAngularRadiusKernel q → G,
      ContMDiffOn (𝓘(ℝ,ActualAngularRadiusKernel q)) (𝓘(ℝ,Skew)) ∞
        f (actualShiftedSliceWindow A B g) ∧
      ∀ u (hu : u ∈ actualShiftedSliceWindow A B g),
        f u = actualShiftGaugeFrame hx ⟨actualShiftedSliceInclusion A B g u,
          actualShiftedSliceInclusion_zero A B g hr u hu⟩ :=
  ⟨actualShiftGaugeFrameOnSlice A B g hr,actualShiftGaugeFrameOnSlice_smooth A B g hr,
    actualShiftGaugeFrameOnSlice_exact A B g hr⟩

#print axioms literal_actual_gauge_product_equivalence_with_physical_inverse
#print axioms literal_intrinsic_gram_smoothness_of_the_true_slice_gauge_frame

end AuditCannasCh24ActualSO3NativeShiftGaugeProduct
