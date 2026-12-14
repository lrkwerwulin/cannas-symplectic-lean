import CannasHarness.Chapter14ActualNativeHolomorphicH11Functoriality
import CannasHarness.Chapter14ActualNativeHolomorphicOneChartKernel

/-! Unlike (0,2), a genuine (1,1) boundary has a (1,0) primitive.
The ambiguity between two such primitives consists exactly of their
holomorphic (1,0) difference, in the true chart coefficient sense;
actual pullback preserves this ambiguity, with the same primitive. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1350000
noncomputable section

open ChartedSpace Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter14ActualComplexification

section Primitive
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable {κ : Type*} [Fintype κ]

theorem cx_actual_native_h11_primitive_images_equal_iff_holomorphic_difference
    (B : Basis κ ℂ (Cx E)) (u v : cxActualNativeSmoothBidegree E M 1 0) :
    cxActualNativeDolbeaultDifferential E M 1 0 u = cxActualNativeDolbeaultDifferential E M 1 0 v ↔
      ∀ (a : M) (t : Fin 1 → κ), DifferentiableOn ℂ
        (fun z => cxActualAtlasFormInChart E M a (u - v).val z (fun i => B (t i)))
        (chartAt E a).target := by
  let d := cxActualNativeDolbeaultDifferential E M 1 0
  have hsub : d (u-v) = d u - d v := map_sub d u v
  have H := cx_actual_native_h10_bar_zero_iff_holomorphic_chart_coeff E M B (u-v)
  constructor
  · intro h
    apply H.mp
    change d (u-v) = 0
    rw [hsub]
    exact sub_eq_zero.mpr h
  · intro h
    have hz : d (u-v) = 0 := H.mpr h
    rw [hsub] at hz
    exact sub_eq_zero.mp hz

variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,F) ∞ N]

theorem cx_actual_native_h11_pullback_equal_primitives_holomorphic_difference
    (B : Basis κ ℂ (Cx E)) (g : M → N) (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g)
    (u v : cxActualNativeSmoothBidegree F N 1 0)
    (h : cxActualNativeDolbeaultDifferential F N 1 0 u = cxActualNativeDolbeaultDifferential F N 1 0 v) :
    ∀ (a : M) (t : Fin 1 → κ), DifferentiableOn ℂ (fun z => cxActualAtlasFormInChart E M a
      (cxActualNativePullbackOneType E M F N g hg (1 : Fin 2) u -
        cxActualNativePullbackOneType E M F N g hg (1 : Fin 2) v).val z (fun i => B (t i)))
      (chartAt E a).target :=
  (cx_actual_native_h11_primitive_images_equal_iff_holomorphic_difference E M B _ _).mp
    ((cx_actual_native_h10_outgoing_pullback E M F N g hg u).trans
      ((congrArg (cxActualNativePullbackTwoType E M F N g hg (1 : Fin 3)) h).trans
        (cx_actual_native_h10_outgoing_pullback E M F N g hg v).symm))

end Primitive

#print axioms cx_actual_native_h11_primitive_images_equal_iff_holomorphic_difference
#print axioms cx_actual_native_h11_pullback_equal_primitives_holomorphic_difference

end CannasHarness.Chapter14ActualComplexification
