import CannasHarness.Chapter24ActualSO3NativeShiftGaugeReconstructionSmooth

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

noncomputable section
open Set Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace AuditCannasCh24ActualSO3NativeShiftGaugeReconstructionSmooth

open CannasHarness Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3CotangentLift Chapter24ActualSO3CoadjointNormalPlane
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3CoadjointRotatedAtlas
  Chapter24ActualSO3ShiftedProduct Chapter24ActualSO3AngularRadiusRegular
  Chapter24ActualSO3AngularRadiusLevelChart Chapter24ActualSO3NativeShiftedZeroChart
  Chapter24ActualSO3NativeShiftLevelInclusion Chapter24ActualSO3NativeShiftGaugeSection
  Chapter24ActualSO3NativeShiftGaugeLocalSmooth Chapter24ActualSO3NativeShiftGaugeProduct
  Chapter24ActualSO3NativeShiftGaugeReconstructionSmooth

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

local instance rawGaugeKernelNormed (q : NativeCotangent) :
    NormedAddCommGroup (ActualAngularRadiusKernel q) :=
  Submodule.normedAddCommGroup (actualAngularRadiusDifferential q).ker
local instance rawGaugeKernelSpace (q : NativeCotangent) :
    NormedSpace ℝ (ActualAngularRadiusKernel q) :=
  Submodule.normedSpace (actualAngularRadiusDifferential q).ker

theorem literal_original_inverse_gauge_smooth_in_the_actual_shifted_product
    (x : Position) (hx : x ≠ 0) (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualCoadjointRotatedChartedSpace A
    let D : Set (G × (ℝ × ℝ)) := {t | 0 < t.2.1}
    let R (t : G × (ℝ × ℝ)) :=
      actualNativeShiftAction t.1 (actualNativeShiftAction (actualShiftGaugeFixedFrame hx)⁻¹
        (actualShiftGaugeSectionFormula hx t.2))
    ContMDiffOn (ModelWithCorners.prod (𝓘(ℝ,Skew)) (𝓘(ℝ,ℝ × ℝ)))
      (ModelWithCorners.prod (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
        (𝓘(ℝ,OrthogonalPlane x))) ∞ R D ∧
    ∀ t (ht : t ∈ D), R t = ((actualShiftGaugeProductEquiv hx).symm (t.1,⟨t.2.1,ht⟩,t.2.2)).val :=
  ⟨actualShiftGaugeProductReconstructionFormula_smooth A,
    actualShiftGaugeProductReconstructionFormula_exact hx⟩

theorem literal_original_inverse_gauge_smooth_in_each_original_level_slice
    (x : Position) (hx : x ≠ 0) (A : NativeSO3CoadjointSpherePatch x hx)
    (q : NativeCotangent) (hq : 0 < actualAngularRadiusSquare q)
    (B : ActualAngularRadiusRegularChart q hq) (g : G)
    (hr : actualAngularRadiusSquare q = inner ℝ x x) :
    let R (t : G × (ℝ × ℝ)) :=
      actualNativeShiftAction t.1 (actualNativeShiftAction (actualShiftGaugeFixedFrame hx)⁻¹
        (actualShiftGaugeSectionFormula hx t.2))
    let N := actualNativeShiftedZeroChart A B g
    let D : Set (G × (ℝ × ℝ)) := {t | 0 < t.2.1 ∧ R t ∈ N.source}
    let k (t : G × (ℝ × ℝ)) : ActualAngularRadiusKernel q := (N (R t)).1.2
    IsOpen D ∧ ContMDiffOn (ModelWithCorners.prod (𝓘(ℝ,Skew)) (𝓘(ℝ,ℝ × ℝ)))
      (𝓘(ℝ,ActualAngularRadiusKernel q)) ∞ k D ∧
      ∀ t ∈ D, k t ∈ actualShiftedSliceWindow A B g ∧ actualShiftedSliceInclusion A B g (k t) = R t :=
  ⟨actualShiftGaugeProductReconstructionSliceDomain_open A B g,
    actualShiftGaugeProductReconstructionSliceCoordinate_smooth A B g,
    actualShiftGaugeProductReconstructionSliceCoordinate_inverse A B g hr⟩

#print axioms literal_original_inverse_gauge_smooth_in_the_actual_shifted_product
#print axioms literal_original_inverse_gauge_smooth_in_each_original_level_slice

end AuditCannasCh24ActualSO3NativeShiftGaugeReconstructionSmooth
