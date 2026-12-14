import CannasHarness.Chapter14ActualRealChartExteriorDoubleAlternation
import CannasHarness.Chapter14ActualRealLiftExteriorCompatibility
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# The same native smooth exterior is square-zero

The inner exterior agrees on the true open chart target, hence at the
level of its real derivative, with continuous signed alternatization.
Genuine Hessian symmetry kills the twice-lifted field. Detection by
real lifts and the true inverse tangent chart recover native zero.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1120000
noncomputable section

open ChartedSpace Module Filter Set
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {κ ν : Type*} [Fintype κ] [Fintype ν] {k : ℕ}

theorem cx_actual_native_d_twice_real_lift_zero (b : Basis κ ℝ E)
    (B : Basis ν ℂ (Cx E)) (a : M) (w : cxNativeCoeffSections E M ∞ k)
    (y : E) (hy : y ∈ (chartAt E a).target) :
    cxActualRealLiftChartForm E M b a
      (cxActualNativeSmoothExterior E M (cxActualNativeSmoothExterior E M w)).val y = 0 := by
  let G := cxActualRealLiftChartForm E M b a w.val
  let H := cxActualRealLiftChartForm E M b a (cxActualNativeSmoothExterior E M w).val
  have hω : ContDiffAt ℝ ∞ G y :=
    (cx_actual_real_lift_chart_norm_smooth E M b a w.val w.property).contDiffAt
      ((chartAt E a).open_target.mem_nhds hy)
  have hOne : H =ᶠ[𝓝 y] cxActualContinuousChartD G :=
    eventually_of_mem ((chartAt E a).open_target.mem_nhds hy) (fun _ hz =>
      cx_actual_native_d_chart_real_lift_alternatize E M b B a w hz)
  have hD : fderiv ℝ H y = fderiv ℝ (cxActualContinuousChartD G) y := hOne.fderiv_eq
  calc
    _ = ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ H y) :=
      cx_actual_native_d_chart_real_lift_alternatize E M b B a
        (cxActualNativeSmoothExterior E M w) hy
    _ = cxActualContinuousChartD (cxActualContinuousChartD G) y :=
      congrArg ContinuousAlternatingMap.alternatizeUncurryFin hD
    _ = 0 := cx_actual_continuous_chart_d_twice_zero G hω

theorem cx_actual_native_d_twice_chart_zero (b : Basis κ ℝ E)
    (B : Basis ν ℂ (Cx E)) (a : M) (w : cxNativeCoeffSections E M ∞ k)
    (y : E) (hy : y ∈ (chartAt E a).target) :
    cxActualAtlasFormInChart E M a
      (cxActualNativeSmoothExterior E M (cxActualNativeSmoothExterior E M w)).val y = 0 := by
  apply cx_actual_alt_ext_on_real_lifts b
  intro v
  exact DFunLike.congr_fun
    (cx_actual_native_d_twice_real_lift_zero E M b B a w y hy) v

theorem cx_actual_native_smooth_exterior_square_zero (w : cxNativeCoeffSections E M ∞ k) :
    cxActualNativeSmoothExterior E M (cxActualNativeSmoothExterior E M w) = 0 := by
  apply Subtype.ext
  funext x
  let e := chartAt E x
  let b := Basis.ofVectorSpace ℝ E
  let B := b.baseChange ℂ
  have hs : x ∈ e.source := mem_chart_source E x
  have H := cx_actual_native_d_twice_chart_zero E M b B x w (e x) (e.map_source hs)
  change cxNativeAtlasCoordinates E M x (e.symm (e x))
      ((cxActualNativeSmoothExterior E M (cxActualNativeSmoothExterior E M w)).val
        (e.symm (e x))) = 0 at H
  rw [e.left_inv hs] at H
  apply cx_actual_native_alt_chart_coordinates_injective E M (k+2) x x hs
  change cxNativeAtlasCoordinates E M x x
      ((cxActualNativeSmoothExterior E M (cxActualNativeSmoothExterior E M w)).val x) =
    cxAltRealPull (cxRealChartDInv E M x x).toLinearMap 0
  rw [map_zero]
  exact H

end

#print axioms cx_actual_native_d_twice_real_lift_zero
#print axioms cx_actual_native_d_twice_chart_zero
#print axioms cx_actual_native_smooth_exterior_square_zero

end CannasHarness.Chapter14ActualComplexification
