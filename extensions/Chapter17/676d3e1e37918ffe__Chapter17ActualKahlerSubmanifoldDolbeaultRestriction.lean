import CannasHarness.Chapter17ActualKahlerAnalyticImmersionNativeForm
import CannasHarness.Chapter17ActualKahlerNativeProductDolbeaultClass

/-! The same native class of the original complex submanifold,
formed on its actual subtype atlas. Pulling back an ambient
primitive, when one is supplied, gives a true native primitive
of the restricted Kähler form; no exactness or nonvanishing is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1680000
noncomputable section

open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter17ActualKahlerGlobal
open Ch17ActualKahlerProduct Ch17ActualKahlerChart Ch17ActualAnalyticPullback
open Chapter14ActualComplexification

section Immersion
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M]
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ,F) ω N]

local notation "EC" => 𝓘(ℂ,E)
local notation "FC" => 𝓘(ℂ,F)
local instance : IsManifold 𝓘(ℂ,F) ∞ N := IsManifold.of_le le_top

theorem cx_kahler_analytic_immersion_cycle_pullback
    (K : NativeKahlerTensor E M) (i : N → M) (hi : ContMDiff FC EC ω i)
    (hinj : ∀ p, Injective (mfderiv FC EC i p : F →L[ℂ] E)) :
    letI : IsManifold EC ∞ M := cx_kahler_general_analytic_smooth K
    cxKahlerGeneralCycle (nativeKahlerAnalyticPullback K i hi hinj) =
      cxActualNativeDolbeaultH11CyclePullback F N E M i (hi.of_le le_top) (cxKahlerGeneralCycle K) :=
  Subtype.ext (cx_kahler_analytic_immersion_eleven_pullback K i hi hinj)

theorem cx_kahler_analytic_immersion_class_pullback
    (K : NativeKahlerTensor E M) (i : N → M) (hi : ContMDiff FC EC ω i)
    (hinj : ∀ p, Injective (mfderiv FC EC i p : F →L[ℂ] E)) :
    letI : IsManifold EC ∞ M := cx_kahler_general_analytic_smooth K
    cxKahlerGeneralClass (nativeKahlerAnalyticPullback K i hi hinj) =
      cxActualNativeDolbeaultH11Pullback F N E M i (hi.of_le le_top) (cxKahlerGeneralClass K) := by
  letI : IsManifold EC ∞ M := cx_kahler_general_analytic_smooth K
  have h := congrArg (cxActualNativeDolbeaultClass F N 1 1)
    (cx_kahler_analytic_immersion_cycle_pullback K i hi hinj)
  exact h.trans
    (cx_actual_native_h11_pullback_class F N E M i (hi.of_le le_top) (cxKahlerGeneralCycle K)).symm

end Immersion

section LiteralSubtype
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  {S : Set M} [ChartedSpace F S] [IsManifold 𝓘(ℂ,F) ω S]

local notation "EC" => 𝓘(ℂ,E)
local notation "FC" => 𝓘(ℂ,F)
local instance : IsManifold 𝓘(ℂ,F) ∞ S := IsManifold.of_le le_top

theorem cx_kahler_submanifold_native_restriction
    (K : NativeKahlerTensor E M) (hι : ContMDiff FC EC ω (Subtype.val : S → M))
    (hinj : ∀ p : S, Injective (mfderiv FC EC (Subtype.val : S → M) p : F →L[ℂ] E)) :
    letI : IsManifold EC ∞ M := cx_kahler_general_analytic_smooth K
    cxKahlerGeneralEleven (originalComplexSubmanifoldKahler K hι hinj) =
      cxActualNativePullbackTwoType F S E M (Subtype.val : S → M) (hι.of_le le_top) (1 : Fin 3)
        (cxKahlerGeneralEleven K) :=
  cx_kahler_analytic_immersion_eleven_pullback K Subtype.val hι hinj

theorem cx_kahler_submanifold_class_restriction
    (K : NativeKahlerTensor E M) (hι : ContMDiff FC EC ω (Subtype.val : S → M))
    (hinj : ∀ p : S, Injective (mfderiv FC EC (Subtype.val : S → M) p : F →L[ℂ] E)) :
    letI : IsManifold EC ∞ M := cx_kahler_general_analytic_smooth K
    cxKahlerGeneralClass (originalComplexSubmanifoldKahler K hι hinj) =
      cxActualNativeDolbeaultH11Pullback F S E M (Subtype.val : S → M) (hι.of_le le_top)
        (cxKahlerGeneralClass K) :=
  cx_kahler_analytic_immersion_class_pullback K Subtype.val hι hinj

theorem cx_kahler_submanifold_actual_primitive_restriction
    (K : NativeKahlerTensor E M) (hι : ContMDiff FC EC ω (Subtype.val : S → M))
    (hinj : ∀ p : S, Injective (mfderiv FC EC (Subtype.val : S → M) p : F →L[ℂ] E)) :
    letI : IsManifold EC ∞ M := cx_kahler_general_analytic_smooth K
    ∀ η : cxActualNativeSmoothBidegree E M 1 0,
      cxActualNativeDolbeaultDifferential E M 1 0 η = cxKahlerGeneralEleven K →
      cxActualNativeDolbeaultDifferential F S 1 0
        (cxActualNativePullbackOneType F S E M (Subtype.val : S → M) (hι.of_le le_top) (1 : Fin 2) η) =
          cxKahlerGeneralEleven (originalComplexSubmanifoldKahler K hι hinj) := by
  letI : IsManifold EC ∞ M := cx_kahler_general_analytic_smooth K
  intro η hη
  have h := cx_actual_native_h10_outgoing_pullback F S E M (Subtype.val : S → M) (hι.of_le le_top) η
  rw [hη] at h
  exact h.trans (cx_kahler_submanifold_native_restriction K hι hinj).symm

end LiteralSubtype

#print axioms cx_kahler_analytic_immersion_cycle_pullback
#print axioms cx_kahler_analytic_immersion_class_pullback
#print axioms cx_kahler_submanifold_native_restriction
#print axioms cx_kahler_submanifold_class_restriction
#print axioms cx_kahler_submanifold_actual_primitive_restriction

end CannasHarness.Chapter17ActualKahlerGlobal
