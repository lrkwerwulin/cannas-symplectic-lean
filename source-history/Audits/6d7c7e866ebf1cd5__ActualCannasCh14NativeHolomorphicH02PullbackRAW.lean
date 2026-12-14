import CannasHarness.Chapter14ActualNativeHolomorphicH02Functoriality

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1120000
noncomputable section

open Module CannasHarness.Chapter14ActualComplexification
open scoped ContDiff Manifold

variable (E M F N : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℂ,F) ∞ N]

theorem raw_native_h02_mixed_chart_three_term_zero (g : M → N)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g) (u : cxActualNativeSmoothBidegree F N 0 1)
    (a : M) (b : N) {z : E} (hz : z ∈ cxActualMapChartDomain E M F N g a b) :
    (cxActualChartExteriorTypeComponents E M ((Basis.ofVectorSpace ℝ E).baseChange ℂ) (0 : Fin 3) a
      (cxActualNativePullbackTwoType E M F N g hg (0 : Fin 3)
        (cxActualNativeDolbeaultDifferential F N 0 1 u)) z).1.val = 0 :=
  cx_actual_native_h02_chart_mixed_composite_zero E M F N ((Basis.ofVectorSpace ℝ E).baseChange ℂ)
    ((Basis.ofVectorSpace ℝ F).baseChange ℂ) g hg u a b hz

theorem raw_native_h02_class_on_literal_mfderiv_pullback (g : M → N)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g) (u : cxActualNativeDolbeaultCycles F N 0 2) :
    ∃ v : cxActualNativeDolbeaultCycles E M 0 2,
      cxActualNativeDolbeaultH02Pullback E M F N g hg (cxActualNativeDolbeaultClass F N 0 2 u) =
        cxActualNativeDolbeaultClass E M 0 2 v ∧
      v.val.val = fun x => cxAltRealPull (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x).toLinearMap (u.val.val (g x)) :=
  ⟨cxActualNativeDolbeaultTwoCyclePullback E M F N g hg u,
    cx_actual_native_h02_pullback_class E M F N g hg u, rfl⟩

theorem raw_native_h02_representative_change_has_actual_pullback_primitive (g : M → N)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g)
    (u v : cxActualNativeDolbeaultCycles F N 0 2)
    (η : cxActualNativeSmoothBidegree F N 0 1)
    (h : cxActualNativeDolbeaultDifferential F N 0 1 η = u.val - v.val) :
    cxActualNativeDolbeaultH02Pullback E M F N g hg (cxActualNativeDolbeaultClass F N 0 2 u) =
      cxActualNativeDolbeaultH02Pullback E M F N g hg (cxActualNativeDolbeaultClass F N 0 2 v) := by
  rw [cx_actual_native_h02_pullback_class, cx_actual_native_h02_pullback_class]
  apply (cx_actual_native_dolbeault_succ_class_eq_iff E M (p := 0) (q := 1) _ _).mpr
  exact ⟨cxActualNativePullbackOneType E M F N g hg (0 : Fin 2) η,
    cx_actual_native_h02_actual_difference_primitive E M F N g hg u v η h⟩

#print axioms raw_native_h02_mixed_chart_three_term_zero
#print axioms raw_native_h02_class_on_literal_mfderiv_pullback
#print axioms raw_native_h02_representative_change_has_actual_pullback_primitive
