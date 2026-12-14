import CannasHarness.Chapter16ActualKahlerSignedExteriorBridge
import CannasHarness.Chapter14ActualNativeDolbeaultQuotient

/-! The actual (1,1) Kähler tensor is both native-closed and
defines its original kernel/image Dolbeault class. No nonzero
claim follows merely from this representative construction. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1420000
noncomputable section

open ChartedSpace Module
open scoped ContDiff Manifold TensorProduct
namespace CannasHarness.Chapter16ActualKahlerBridge
open Ch17ActualKahlerProduct Ch17ActualKahlerChart Chapter14ActualComplexification

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (KahlerCoord n) M]
local notation "V" => KahlerCoord n
local notation "IR" => 𝓘(ℝ,V)
variable [IsManifold 𝓘(ℂ,KahlerCoord n) ∞ M]

theorem cx_actual_kahler_native_separate_closed (K : NativeKahlerTensor V M) :
    cxActualNativePartial V M (cxActualNativeKahlerEleven K) = 0 ∧
    cxActualNativeBarPartial V M (cxActualNativeKahlerEleven K) = 0 := by
  have hd := cx_actual_kahler_intrinsic_exterior_zero K
  constructor
  · change cxActualNativeTypeProjectionLinear V M (2 : Fin 4)
      (cxActualNativeSmoothExterior V M (cxActualNativeKahlerSmoothForm K)) = 0
    rw [hd]
    exact map_zero (cxActualNativeTypeProjectionLinear V M (2 : Fin 4))
  · change cxActualNativeTypeProjectionLinear V M (1 : Fin 4)
      (cxActualNativeSmoothExterior V M (cxActualNativeKahlerSmoothForm K)) = 0
    rw [hd]
    exact map_zero (cxActualNativeTypeProjectionLinear V M (1 : Fin 4))

def cxActualNativeKahlerDolbeaultCycle (K : NativeKahlerTensor V M) :
    cxActualNativeDolbeaultCycles V M 1 1 :=
  ⟨cxActualNativeKahlerEleven K,(cx_actual_kahler_native_separate_closed K).2⟩

def cxActualNativeKahlerDolbeaultClass (K : NativeKahlerTensor V M) :
    cxActualNativeDolbeaultCohomology V M 1 1 :=
  cxActualNativeDolbeaultClass V M 1 1 (cxActualNativeKahlerDolbeaultCycle K)

theorem cx_actual_kahler_class_chart_original_representative (K : NativeKahlerTensor V M)
    (a : M) (z : V) (hz : z ∈ (chartAt V a).target) :
    ∃ c : cxActualNativeDolbeaultCycles V M 1 1,
      cxActualNativeDolbeaultClass V M 1 1 c = cxActualNativeKahlerDolbeaultClass K ∧
      cxActualAtlasFormInChart V M a c.val.val z = nativeBookKahlerComplexification K a z :=
  ⟨cxActualNativeKahlerDolbeaultCycle K, rfl, cx_actual_kahler_intrinsic_chart_is_printed K a z hz⟩

#print axioms cx_actual_kahler_native_separate_closed
#print axioms cxActualNativeKahlerDolbeaultCycle
#print axioms cxActualNativeKahlerDolbeaultClass
#print axioms cx_actual_kahler_class_chart_original_representative

end CannasHarness.Chapter16ActualKahlerBridge
