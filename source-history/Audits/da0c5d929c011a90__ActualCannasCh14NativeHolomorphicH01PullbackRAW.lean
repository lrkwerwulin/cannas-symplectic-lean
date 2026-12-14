import CannasHarness.Chapter14ActualNativeHolomorphicH01Functoriality

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
noncomputable section

open CannasHarness.Chapter14ActualComplexification
open scoped ContDiff Manifold

variable (E M F N : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℂ,F) ∞ N]

theorem raw_native_h01_class_on_literal_mfderiv_pullback (g : M → N)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g) (u : cxActualNativeDolbeaultCycles F N 0 1) :
    ∃ v : cxActualNativeDolbeaultCycles E M 0 1,
      cxActualNativeDolbeaultH01Pullback E M F N g hg (cxActualNativeDolbeaultClass F N 0 1 u) =
        cxActualNativeDolbeaultClass E M 0 1 v ∧
      v.val.val = fun x => cxAltRealPull (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x).toLinearMap (u.val.val (g x)) :=
  ⟨cxActualNativeDolbeaultOneCyclePullback E M F N g hg u,
    cx_actual_native_h01_pullback_class E M F N g hg u, rfl⟩

theorem raw_native_h01_pullback_actual_coboundary (g : M → N)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g)
    (u : cxActualNativeDolbeaultCycles F N 0 1)
    (v : cxActualNativeSmoothBidegree F N 0 0) (hv : cxActualNativeDolbeaultDifferential F N 0 0 v = u.val) :
    cxActualNativeDolbeaultH01Pullback E M F N g hg (cxActualNativeDolbeaultClass F N 0 1 u) = 0 := by
  rw [cx_actual_native_h01_pullback_class]
  apply (cx_actual_native_dolbeault_succ_class_zero_iff E M (p := 0) (q := 0)
    (cxActualNativeDolbeaultOneCyclePullback E M F N g hg u)).mpr
  exact ⟨cxActualNativePullbackZero E M F N g hg v,
    (cx_actual_native_h01_incoming_pullback E M F N g hg v).trans
      (congrArg (cxActualNativePullbackOneType E M F N g hg (0 : Fin 2)) hv)⟩

#print axioms raw_native_h01_class_on_literal_mfderiv_pullback
#print axioms raw_native_h01_pullback_actual_coboundary
