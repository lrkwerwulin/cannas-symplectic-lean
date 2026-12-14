import CannasHarness.Chapter16ActualKahlerNativeDolbeaultClass

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000
noncomputable section

open ChartedSpace Module
open scoped Manifold ContDiff TensorProduct

open CannasHarness.Ch17ActualKahlerProduct CannasHarness.Ch17ActualKahlerChart
open CannasHarness.Chapter14ActualComplexification CannasHarness.Chapter16ActualKahlerBridge

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (KahlerCoord n) M]
local notation "V" => KahlerCoord n
local notation "IR" => 𝓘(ℝ,V)
variable [IsManifold 𝓘(ℂ,KahlerCoord n) ∞ M]

theorem raw_cannas_native_kahler_class_same_literal_real_representative
    (K : NativeKahlerTensor V M) (x : M) (u : Fin 2 → TangentSpace IR x) :
    ∃ c : cxActualNativeDolbeaultCycles V M 1 1,
      cxActualNativeDolbeaultClass V M 1 1 c = cxActualNativeKahlerDolbeaultClass K ∧
      c.val.val x (fun i => realLift (TangentSpace IR x) (u i)) = (K.omega x (u 0) (u 1) : ℂ) :=
  ⟨cxActualNativeKahlerDolbeaultCycle K, rfl, cx_actual_kahler_intrinsic_on_real K x u⟩

theorem raw_cannas_native_kahler_class_has_original_signed_chart_representative
    (K : NativeKahlerTensor V M) (a : M) (z : V) (hz : z ∈ (chartAt V a).target) :
    ∃ c : cxActualNativeDolbeaultCycles V M 1 1,
      cxActualNativeDolbeaultClass V M 1 1 c = cxActualNativeKahlerDolbeaultClass K ∧
      cxActualAtlasFormInChart V M a c.val.val z = nativeBookKahlerComplexification K a z :=
  cx_actual_kahler_class_chart_original_representative K a z hz

theorem raw_cannas_same_native_kahler_components_zero (K : NativeKahlerTensor V M) :
    cxActualNativePartial V M (cxActualNativeKahlerEleven K) = 0 ∧
    cxActualNativeDolbeaultDifferential V M 1 1 (cxActualNativeKahlerEleven K) = 0 :=
  cx_actual_kahler_native_separate_closed K

#print axioms raw_cannas_native_kahler_class_same_literal_real_representative
#print axioms raw_cannas_native_kahler_class_has_original_signed_chart_representative
#print axioms raw_cannas_same_native_kahler_components_zero
