import CannasHarness.Chapter24ActualSO3NativeShiftGaugeDiffeomorph

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

noncomputable section
open Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace AuditCannasCh24ActualSO3NativeShiftGaugeDiffeomorph

open CannasHarness Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3CotangentLift Chapter24ActualSO3CoadjointNormalPlane
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3ShiftedProduct
  Chapter24ActualSO3NativeShiftFree Chapter24ActualSO3NativeShiftGaugeFrame
  Chapter24ActualSO3NativeShiftGaugeSection Chapter24ActualSO3NativeShiftGaugeLocalSmooth
  Chapter24ActualSO3NativeShiftLevelAtlas Chapter24ActualSO3NativeShiftGaugeDiffeomorph

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

theorem literal_product_gauge_diffeomorphism_for_the_actual_original_shifted_level
    (x : Position) (hx : x ≠ 0) (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualShiftLevelChartedSpace A
    ∃ e : ActualShiftedZero x ≃ₘ⟮𝓘(ℝ,EuclideanSpace ℝ (Fin 5)),
        ModelWithCorners.prod (𝓘(ℝ,Skew)) (𝓘(ℝ,ℝ × ℝ))⟯ actualShiftGaugePositiveParams,
      (∀ z : ActualShiftedZero x,
        (e z).val = (actualShiftGaugeFrame hx z,(‖z.val.1.proj‖,
          z.val.1.snd (‖z.val.1.proj‖⁻¹ • z.val.1.proj)))) ∧
      (∀ t : actualShiftGaugePositiveParams,
        (e.symm t).val = actualNativeShiftAction t.val.1
          (actualNativeShiftAction (actualShiftGaugeFixedFrame hx)⁻¹
            (actualShiftGaugeSectionFormula hx t.val.2))) :=
  ⟨actualShiftGaugeOpenDiffeomorph A,fun _ => rfl,actualShiftGaugeOpenEquiv_inverse_value hx⟩

#print axioms literal_product_gauge_diffeomorphism_for_the_actual_original_shifted_level

end AuditCannasCh24ActualSO3NativeShiftGaugeDiffeomorph
