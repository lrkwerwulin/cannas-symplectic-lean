import CannasHarness.Chapter14ActualNativeHolomorphicOneExterior

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 930000
noncomputable section

open CannasHarness.Chapter14ActualComplexification
open scoped ContDiff Manifold

variable (E M F N : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℂ,F) ∞ N]

theorem raw_native_one_exterior_actual_pullback (g : M → N)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g) (w : cxNativeCoeffSections F N ∞ 1) :
    (cxActualNativeSmoothExterior E M (cxActualNativePullbackOne E M F N g hg w)).val =
      (fun x => cxAltRealPull (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x).toLinearMap
        ((cxActualNativeSmoothExterior F N w).val (g x))) :=
  cx_actual_native_d_one_holomorphic_pullback E M F N g hg w

theorem raw_native_one_actual_partial_bar_pullback (g : M → N)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g) (p : Fin 2)
    (w : cxNativeCoeffTypeSections F N ∞ 1 p) :
    (cxActualNativePartial E M (cxActualNativePullbackOneType E M F N g hg p w)).val =
      (fun x => cxAltRealPull (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x).toLinearMap
        ((cxActualNativePartial F N w).val (g x))) ∧
    (cxActualNativeBarPartial E M (cxActualNativePullbackOneType E M F N g hg p w)).val =
      (fun x => cxAltRealPull (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x).toLinearMap
        ((cxActualNativeBarPartial F N w).val (g x))) :=
  cx_actual_native_d_one_typed_holomorphic_pullback E M F N g hg p w

#print axioms raw_native_one_exterior_actual_pullback
#print axioms raw_native_one_actual_partial_bar_pullback
