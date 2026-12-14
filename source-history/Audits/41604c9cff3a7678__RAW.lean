import CannasHarness.Chapter25NativeMixedDualTensor
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open scoped TensorProduct
namespace CannasHarness.Smooth.Ch25NativeDirectSum
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem raw_ch25_actual_mixed_dual_tensors_recover_signed_cross_evaluation (P : E →L[ℝ] E)
    (hp : P.comp P = P) :
    ∃ e : (Module.Dual ℝ (nativeVertical P) ⊗[ℝ] Module.Dual ℝ (nativeHorizontal P)) ≃ₗ[ℝ]
        LinearMap.range (mixedTwoProjection (W:=ℝ) P),
      ∀ (f : Module.Dual ℝ (nativeVertical P)) (g : Module.Dual ℝ (nativeHorizontal P))
          (v : Fin 2 → E),
        (e (f ⊗ₜ[ℝ] g)).val v =
          f (nativeVertArg P (v 0)) * g (nativeHorizArg P (v 1)) -
          f (nativeVertArg P (v 1)) * g (nativeHorizArg P (v 0)) :=
  ⟨nativeMixedDualTensorEquiv P hp,nativeMixedDualTensor_simple_eval P hp⟩
#print axioms raw_ch25_actual_mixed_dual_tensors_recover_signed_cross_evaluation
end CannasHarness.Smooth.Ch25NativeDirectSum
