import CannasHarness.Chapter14ActualNativeHolomorphicDegreeZero

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1140000
noncomputable section

open ChartedSpace Module
open scoped ContDiff Manifold
namespace ActualCannasCh14NativeHolomorphicDegreeZeroRAW
open CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

theorem actual_book_bar_scalar_iff_complex_differentiable (w : cxActualNativeSmoothBidegree E M 0 0) :
    cxActualNativeDolbeaultDifferential E M 0 0 w = 0 ↔
      ∀ a : M, DifferentiableOn ℂ (fun y : E => w.val ((chartAt E a).symm y) Fin.elim0)
        (chartAt E a).target :=
  cx_actual_native_bar_scalar_zero_iff_holomorphic_charts E M w

theorem actual_chart_holomorphic_identification :
    Nonempty (cxActualNativeChartHolomorphicScalars E M ≃ₗ[ℂ]
      cxActualNativeDolbeaultCohomology E M 0 0) :=
  ⟨cxActualNativeHolomorphicDegreeZeroEquiv E M⟩

theorem actual_kernel_identification_reads_exact_scalar (f : cxActualNativeChartHolomorphicScalars E M)
    (x : M) : (cxActualNativeHolomorphicZeroCyclesEquiv E M f).val.val x Fin.elim0 = f.val x :=
  rfl

theorem actual_quotient_identification_is_native_class (f : cxActualNativeChartHolomorphicScalars E M) :
    cxActualNativeHolomorphicDegreeZeroEquiv E M f =
      cxActualNativeDolbeaultClass E M 0 0 (cxActualNativeHolomorphicZeroCyclesEquiv E M f) :=
  cx_actual_native_holomorphic_degree_zero_class E M f

end

#print axioms actual_book_bar_scalar_iff_complex_differentiable
#print axioms actual_chart_holomorphic_identification

end ActualCannasCh14NativeHolomorphicDegreeZeroRAW
