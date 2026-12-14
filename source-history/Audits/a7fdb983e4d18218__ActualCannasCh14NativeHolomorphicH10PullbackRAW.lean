import CannasHarness.Chapter14ActualNativeHolomorphicH10Functoriality
import CannasHarness.Chapter14ActualNativeHolomorphicOneChartKernel

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1150000
noncomputable section

open CannasHarness.Chapter14ActualComplexification
open ChartedSpace Module
open scoped ContDiff Manifold

variable (E M F N : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℂ,F) ∞ N]

theorem raw_native_h10_class_on_literal_mfderiv_pullback (g : M → N)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g) (u : cxActualNativeDolbeaultCycles F N 1 0) :
    ∃ v : cxActualNativeDolbeaultCycles E M 1 0,
      cxActualNativeDolbeaultH10Pullback E M F N g hg (cxActualNativeDolbeaultClass F N 1 0 u) =
        cxActualNativeDolbeaultClass E M 1 0 v ∧
      v.val.val = fun x => cxAltRealPull (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x).toLinearMap (u.val.val (g x)) :=
  ⟨cxActualNativeDolbeaultH10CyclePullback E M F N g hg u,
    cx_actual_native_h10_pullback_class E M F N g hg u, rfl⟩

omit [FiniteDimensional ℝ F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [ChartedSpace F N] [IsManifold 𝓘(ℂ,F) ∞ N] in
theorem raw_native_h10_actual_holomorphic_coeff_for_each_class
    (c : cxActualNativeDolbeaultCohomology E M 1 0) :
    ∃ u : cxActualNativeDolbeaultCycles E M 1 0,
      cxActualNativeDolbeaultClass E M 1 0 u = c ∧
      ∀ (a : M) (t : Fin 1 → Basis.ofVectorSpaceIndex ℝ E),
        DifferentiableOn ℂ (fun y => cxActualAtlasFormInChart E M a u.val.val y
          (fun i => ((Basis.ofVectorSpace ℝ E).baseChange ℂ) (t i))) (chartAt E a).target := by
  obtain ⟨u,hu⟩ := cx_actual_native_dolbeault_class_surjective E M 1 0 c
  exact ⟨u,hu,(cx_actual_native_h10_bar_zero_iff_holomorphic_chart_coeff E M
    ((Basis.ofVectorSpace ℝ E).baseChange ℂ) u.val).mp u.property⟩

#print axioms raw_native_h10_class_on_literal_mfderiv_pullback
#print axioms raw_native_h10_actual_holomorphic_coeff_for_each_class
