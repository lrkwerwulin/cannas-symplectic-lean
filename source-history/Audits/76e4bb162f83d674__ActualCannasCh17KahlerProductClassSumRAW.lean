import CannasHarness.Chapter17ActualKahlerNativeProductDolbeaultClass

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1130000
noncomputable section

open ChartedSpace Module
open scoped ContDiff Manifold TensorProduct CannasHarness.Ch17ActualKahlerProduct
open CannasHarness.Ch17ActualKahlerProduct CannasHarness.Chapter17ActualKahlerGlobal
open CannasHarness.Chapter14ActualComplexification

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ,F) ∞ N]

local instance : IsManifold 𝓘(ℂ,E × F) ∞ (M × N) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ,F)) M N

theorem raw_kahler_product_cycle_is_same_real_product_form
    (K : NativeKahlerTensor E M) (L : NativeKahlerTensor F N) (p : M × N)
    (v : Fin 2 → TangentSpace 𝓘(ℝ,E × F) p) :
    (cxKahlerGeneralCycle (nativeProductKahler K L)).val.val p
      (fun j => realLift (TangentSpace 𝓘(ℝ,E × F) p) (v j)) =
        ((nativeProductKahler K L).omega p (v 0) (v 1) : ℂ) :=
  cx_kahler_general_intrinsic_on_real (nativeProductKahler K L) p v

theorem raw_kahler_product_class_is_true_fst_snd_sum
    (K : NativeKahlerTensor E M) (L : NativeKahlerTensor F N) :
    cxKahlerGeneralClass (nativeProductKahler K L) =
      cxActualNativeDolbeaultH11Pullback (E × F) (M × N) E M Prod.fst
        (cx_kahler_product_fst_holomorphic (E := E) (M := M) (F := F) (N := N))
        (cxKahlerGeneralClass K) +
      cxActualNativeDolbeaultH11Pullback (E × F) (M × N) F N Prod.snd
        (cx_kahler_product_snd_holomorphic (E := E) (M := M) (F := F) (N := N))
        (cxKahlerGeneralClass L) :=
  cx_kahler_product_dolbeault_class_sum K L

#print axioms raw_kahler_product_cycle_is_same_real_product_form
#print axioms raw_kahler_product_class_is_true_fst_snd_sum
