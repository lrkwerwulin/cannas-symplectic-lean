import CannasHarness.Chapter14ActualNativeBarScalarPullback

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section

open CannasHarness.Chapter14ActualComplexification
open ChartedSpace
open scoped ContDiff Manifold

variable (E M F N : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ,F) ∞ N]

theorem raw_native_zero_pullback_value_and_bar (g : M → N)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g) (u : cxActualNativeSmoothBidegree F N 0 0) :
    (∀ x : M,
      (cxActualNativePullbackZero E M F N g hg u).val x Fin.elim0 = u.val (g x) Fin.elim0) ∧
    (cxActualNativeDolbeaultDifferential E M 0 0
      (cxActualNativePullbackZero E M F N g hg u)).val =
        (fun x => cxAltRealPull (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x).toLinearMap
          ((cxActualNativeDolbeaultDifferential F N 0 0 u).val (g x))) := by
  refine ⟨congrFun (cx_actual_native_pullback_zero_value E M F N g hg u), ?_⟩
  exact cx_actual_native_bar_pullback_zero E M F N g hg u

theorem raw_native_zero_pullback_closed (g : M → N) (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g)
    (w : cxActualNativeSmoothBidegree F N 0 0)
    (h : cxActualNativeDolbeaultDifferential F N 0 0 w = 0) :
    cxActualNativeDolbeaultDifferential E M 0 0 (cxActualNativePullbackZero E M F N g hg w) = 0 :=
  cx_actual_native_holomorphic_pullback_zero_preserves_cycles E M F N g hg ⟨w,h⟩

#print axioms raw_native_zero_pullback_value_and_bar
#print axioms raw_native_zero_pullback_closed
