import CannasHarness.Chapter17ActualComplexSubmanifoldKahler
import CannasHarness.Chapter17ActualKahlerGeneralClosedExterior
import CannasHarness.Chapter14ActualNativeHolomorphicTwoProjections

/-! Scalar extension commutes with the actual real tangent
pullback of the original analytic Kähler immersion. The same
given source and ambient chart atlases are used throughout. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1680000
noncomputable section

open Set Function
open scoped ContDiff Manifold TensorProduct
namespace CannasHarness.Chapter17ActualKahlerGlobal
open Ch17ActualKahlerProduct Ch17ActualKahlerChart Ch17ActualAnalyticPullback
open Chapter14ActualComplexification

section Immersion
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E] [TopologicalSpace M] [ChartedSpace E M]
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℂ,F) ω N]

local notation "EC" => 𝓘(ℂ,E)
local notation "FC" => 𝓘(ℂ,F)
local notation "ER" => 𝓘(ℝ,E)
local notation "FR" => 𝓘(ℝ,F)

theorem cx_kahler_analytic_immersion_intrinsic_pullback
    (K : NativeKahlerTensor E M) (i : N → M) (hi : ContMDiff FC EC ω i)
    (hinj : ∀ p, Injective (mfderiv FC EC i p : F →L[ℂ] E)) :
    cxKahlerGeneralIntrinsic (nativeKahlerAnalyticPullback K i hi hinj) =
      cxNativeFieldPull F N E M i (cxKahlerGeneralIntrinsic K) := by
  funext p
  apply actualAltTwo_ext_of_realLifts
  intro u v
  let t := altTwoArgs u v
  let P := TangentSpace FR p
  let D := mfderiv FR ER i p
  have ht : (fun j => realLift P (t j)) = altTwoArgs (realLift P u) (realLift P v) := by
    funext j
    fin_cases j <;> rfl
  change cxKahlerGeneralIntrinsic (nativeKahlerAnalyticPullback K i hi hinj) p
      (altTwoArgs (realLift P u) (realLift P v)) =
    cxNativeFieldPull F N E M i (cxKahlerGeneralIntrinsic K) p
      (altTwoArgs (realLift P u) (realLift P v))
  rw [← ht]
  have hp := cx_native_field_pull_on_pure_tensors F N E M i (cxKahlerGeneralIntrinsic K) p
    (fun _ => 1) t
  change cxNativeFieldPull F N E M i (cxKahlerGeneralIntrinsic K) p (fun j => realLift P (t j)) =
    cxKahlerGeneralIntrinsic K (i p) (fun j => realLift (TangentSpace ER (i p)) (D (t j))) at hp
  rw [hp,cx_kahler_general_intrinsic_on_real,cx_kahler_general_intrinsic_on_real]
  exact congrArg (fun r : ℝ => (r : ℂ))
    (nativeKahlerAnalyticPullback_omega K i hi hinj p u v)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

local instance : IsManifold 𝓘(ℂ,F) ∞ N := IsManifold.of_le le_top

theorem cx_kahler_analytic_immersion_smooth_pullback
    (K : NativeKahlerTensor E M) (i : N → M) (hi : ContMDiff FC EC ω i)
    (hinj : ∀ p, Injective (mfderiv FC EC i p : F →L[ℂ] E)) :
    letI : IsManifold EC ∞ M := cx_kahler_general_analytic_smooth K
    cxKahlerGeneralSmooth (nativeKahlerAnalyticPullback K i hi hinj) =
      cxActualNativePullbackTwo F N E M i (hi.of_le le_top) (cxKahlerGeneralSmooth K) :=
  Subtype.ext (cx_kahler_analytic_immersion_intrinsic_pullback K i hi hinj)

theorem cx_kahler_analytic_immersion_eleven_pullback
    (K : NativeKahlerTensor E M) (i : N → M) (hi : ContMDiff FC EC ω i)
    (hinj : ∀ p, Injective (mfderiv FC EC i p : F →L[ℂ] E)) :
    letI : IsManifold EC ∞ M := cx_kahler_general_analytic_smooth K
    cxKahlerGeneralEleven (nativeKahlerAnalyticPullback K i hi hinj) =
      cxActualNativePullbackTwoType F N E M i (hi.of_le le_top) (1 : Fin 3) (cxKahlerGeneralEleven K) :=
  Subtype.ext (cx_kahler_analytic_immersion_intrinsic_pullback K i hi hinj)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem cx_kahler_analytic_immersion_actual_chart_pairing
    (K : NativeKahlerTensor E M) (i : N → M) (hi : ContMDiff FC EC ω i)
    (hinj : ∀ p, Injective (mfderiv FC EC i p : F →L[ℂ] E))
    (a : N) (b : M) (v : Fin 2 → F) :
    let G := cxActualMapInCharts F N E M i a b
    EqOn
      (fun z => nativeChartPairing (nativeKahlerAnalyticPullback K i hi hinj).omega a z (v 0) (v 1))
      (fun z => nativeChartPairing K.omega b (G z) (fderiv ℝ G z (v 0)) (fderiv ℝ G z (v 1)))
      (cxActualMapChartDomain F N E M i a b) := by
  letI : IsManifold EC ∞ M := cx_kahler_general_analytic_smooth K
  intro G z hz
  let B := nativeKahlerAnalyticPullback K i hi hinj
  have h₁ := cx_kahler_general_intrinsic_chart_on_real B a z hz.1 v
  have hzG : G z ∈ (chartAt E b).target := (chartAt E b).map_source hz.2
  have h₃ := cx_kahler_general_intrinsic_chart_on_real K b (G z) hzG (fun j => fderiv ℝ G z (v j))
  have h₂ := cx_actual_native_two_pull_chart_eqOn_real F N E M i (hi.of_le le_top)
    (cxKahlerGeneralIntrinsic K) a b v
  dsimp only at h₂
  rw [← cx_kahler_analytic_immersion_intrinsic_pullback K i hi hinj] at h₂
  exact Complex.ofReal_injective (h₁.symm.trans ((h₂ hz).trans h₃))

end Immersion

#print axioms cx_kahler_analytic_immersion_intrinsic_pullback
#print axioms cx_kahler_analytic_immersion_smooth_pullback
#print axioms cx_kahler_analytic_immersion_eleven_pullback
#print axioms cx_kahler_analytic_immersion_actual_chart_pairing

end CannasHarness.Chapter17ActualKahlerGlobal
