import CannasHarness.Chapter17ActualKahlerSubmanifoldDolbeaultRestriction

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Set Function
open scoped ContDiff Manifold
open CannasHarness.Ch17ActualKahlerProduct
open CannasHarness.Ch17ActualAnalyticPullback
open CannasHarness.Chapter14ActualComplexification
open CannasHarness.Chapter17ActualKahlerGlobal

section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  {S : Set M} [ChartedSpace F S] [IsManifold 𝓘(ℂ,F) ω S]
local instance : IsManifold 𝓘(ℂ,F) ∞ S := IsManifold.of_le le_top

theorem actualKahlerComplexSubmanifoldNativeFormAndClassRAW
    (K : NativeKahlerTensor E M)
    (hι : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ω (Subtype.val : S → M))
    (hinj : ∀ p : S, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) (Subtype.val : S → M) p : F →L[ℂ] E)) :
    letI : IsManifold 𝓘(ℂ,E) ∞ M := cx_kahler_general_analytic_smooth K
    let i : S → M := Subtype.val
    let K' := originalComplexSubmanifoldKahler K hι hinj
    (cxKahlerGeneralSmooth K' =
       cxActualNativePullbackTwo F S E M i (hι.of_le le_top) (cxKahlerGeneralSmooth K)) ∧
    (cxKahlerGeneralClass K' =
       cxActualNativeDolbeaultH11Pullback F S E M i (hι.of_le le_top) (cxKahlerGeneralClass K)) :=
  ⟨cx_kahler_analytic_immersion_smooth_pullback K Subtype.val hι hinj,
    cx_kahler_submanifold_class_restriction K hι hinj⟩
end

#print axioms actualKahlerComplexSubmanifoldNativeFormAndClassRAW
#print axioms CannasHarness.Chapter17ActualKahlerGlobal.cx_kahler_analytic_immersion_actual_chart_pairing
#print axioms CannasHarness.Chapter17ActualKahlerGlobal.cx_kahler_submanifold_native_restriction
#print axioms CannasHarness.Chapter17ActualKahlerGlobal.cx_kahler_submanifold_actual_primitive_restriction
