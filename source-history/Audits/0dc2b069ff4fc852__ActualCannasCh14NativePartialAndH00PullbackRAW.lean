import CannasHarness.Chapter14ActualNativePartialScalarPullback
import CannasHarness.Chapter14ActualNativeHolomorphicH00Pullback

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 930000
noncomputable section

open CannasHarness.Chapter14ActualComplexification
open scoped Manifold ContDiff

variable (E M F N : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ,F) ∞ N]

theorem raw_native_partial_zero_actual_mfderiv (g : M → N)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g) (w : cxActualNativeSmoothBidegree F N 0 0) :
    (cxActualNativePartial E M (cxActualNativePullbackZero E M F N g hg w)).val =
      (fun x => cxAltRealPull (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x).toLinearMap
        ((cxActualNativePartial F N w).val (g x))) :=
  cx_actual_native_partial_pullback_zero E M F N g hg w

theorem raw_native_h00_original_class_and_scalar (g : M → N)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g) (u : cxActualNativeDolbeaultCycles F N 0 0) :
    cxActualNativeDolbeaultH00Pullback E M F N g hg (cxActualNativeDolbeaultClass F N 0 0 u) =
      cxActualNativeDolbeaultClass E M 0 0
        ⟨cxActualNativePullbackZero E M F N g hg u.val,
          cx_actual_native_holomorphic_pullback_zero_preserves_cycles E M F N g hg u⟩ ∧
    ∀ x : M, ((cxActualNativeHolomorphicDegreeZeroEquiv E M).symm
      (cxActualNativeDolbeaultH00Pullback E M F N g hg (cxActualNativeDolbeaultClass F N 0 0 u))).val x =
      cxActualNativeZeroValue F N u.val.val (g x) := by
  refine ⟨cx_actual_native_h00_pullback_class E M F N g hg u, fun x => ?_⟩
  rw [cx_actual_native_h00_pullback_scalar, cx_actual_native_h00_scalar_read_class]
  rfl

#print axioms raw_native_partial_zero_actual_mfderiv
#print axioms raw_native_h00_original_class_and_scalar
