import CannasHarness.Chapter17ActualKahlerNativeProductPullbackSum
import CannasHarness.Chapter16ActualKahlerNativeDolbeaultClass

/-! For the very same generic complexified representatives, the
genuine H^(1,1) class of the actual product is the sum of the two
actual projection pullbacks. No claim of nonvanishing. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1620000
noncomputable section

open ChartedSpace Module
open scoped ContDiff Manifold CannasHarness.Ch17ActualKahlerProduct
namespace CannasHarness.Chapter17ActualKahlerGlobal
open Ch17ActualKahlerProduct Ch17ActualKahlerChart Chapter14ActualComplexification
open Chapter16ActualKahlerBridge

section General
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

theorem cx_kahler_general_bar_closed (K : NativeKahlerTensor E M) :
    cxActualNativeDolbeaultDifferential E M 1 1 (cxKahlerGeneralEleven K) = 0 := by
  change cxActualNativeTypeProjectionLinear E M (1 : Fin 4)
    (cxActualNativeSmoothExterior E M (cxKahlerGeneralSmooth K)) = 0
  rw [cx_kahler_general_exterior_zero K]
  exact map_zero (cxActualNativeTypeProjectionLinear E M (1 : Fin 4))

def cxKahlerGeneralCycle (K : NativeKahlerTensor E M) : cxActualNativeDolbeaultCycles E M 1 1 :=
  ⟨cxKahlerGeneralEleven K,cx_kahler_general_bar_closed K⟩

def cxKahlerGeneralClass (K : NativeKahlerTensor E M) : cxActualNativeDolbeaultCohomology E M 1 1 :=
  cxActualNativeDolbeaultClass E M 1 1 (cxKahlerGeneralCycle K)

end General

section ExactPrior
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (KahlerCoord n) M]
  [IsManifold 𝓘(ℂ,KahlerCoord n) ∞ M]

theorem cx_kahler_general_class_agrees_exact_coordinate_bridge (K : NativeKahlerTensor (KahlerCoord n) M) :
    cxKahlerGeneralClass K = cxActualNativeKahlerDolbeaultClass K :=
  congrArg (cxActualNativeDolbeaultClass (KahlerCoord n) M 1 1)
    (Subtype.ext (Subtype.ext (cx_kahler_general_intrinsic_agrees_exact_coordinate_bridge K)))

end ExactPrior

section Product
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ,F) ∞ N]

local instance : IsManifold 𝓘(ℂ,E × F) ∞ (M × N) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ,F)) M N

theorem cx_kahler_product_dolbeault_class_sum (K : NativeKahlerTensor E M) (L : NativeKahlerTensor F N) :
    cxKahlerGeneralClass (nativeProductKahler K L) =
      cxActualNativeDolbeaultH11Pullback (E × F) (M × N) E M Prod.fst
        (cx_kahler_product_fst_holomorphic (E := E) (M := M) (F := F) (N := N))
        (cxKahlerGeneralClass K) +
      cxActualNativeDolbeaultH11Pullback (E × F) (M × N) F N Prod.snd
        (cx_kahler_product_snd_holomorphic (E := E) (M := M) (F := F) (N := N))
        (cxKahlerGeneralClass L) := by
  let hf := cx_kahler_product_fst_holomorphic (E := E) (M := M) (F := F) (N := N)
  let hs := cx_kahler_product_snd_holomorphic (E := E) (M := M) (F := F) (N := N)
  let cf := cxActualNativeDolbeaultH11CyclePullback (E × F) (M × N) E M Prod.fst hf
    (cxKahlerGeneralCycle K)
  let cs := cxActualNativeDolbeaultH11CyclePullback (E × F) (M × N) F N Prod.snd hs
    (cxKahlerGeneralCycle L)
  let Q := cxActualNativeDolbeaultClass (E × F) (M × N) 1 1
  have h : cxKahlerGeneralCycle (nativeProductKahler K L) = cf + cs :=
    Subtype.ext (cx_kahler_product_actual_eleven_pullback_sum K L)
  have h₁ := cx_actual_native_h11_pullback_class (E × F) (M × N) E M Prod.fst hf (cxKahlerGeneralCycle K)
  have h₂ := cx_actual_native_h11_pullback_class (E × F) (M × N) F N Prod.snd hs (cxKahlerGeneralCycle L)
  calc
    cxKahlerGeneralClass (nativeProductKahler K L) = Q (cf + cs) := congrArg Q h
    _ = Q cf + Q cs := map_add Q cf cs
    _ = _ := congrArg₂ (· + ·) h₁.symm h₂.symm

end Product

#print axioms cx_kahler_general_bar_closed
#print axioms cxKahlerGeneralCycle
#print axioms cxKahlerGeneralClass
#print axioms cx_kahler_general_class_agrees_exact_coordinate_bridge
#print axioms cx_kahler_product_dolbeault_class_sum

end CannasHarness.Chapter17ActualKahlerGlobal
