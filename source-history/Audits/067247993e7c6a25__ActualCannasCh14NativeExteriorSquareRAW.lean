import CannasHarness.Chapter14ActualNativeSmoothExteriorSquare

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1060000
noncomputable section

open ChartedSpace Module
open scoped ContDiff Manifold BigOperators
namespace ActualCannasCh14NativeExteriorSquareRAW
open CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {κ ν : Type*} [Fintype κ] [Fintype ν] {k : ℕ}

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem actual_signed_double_pairs_of_original_norm_chart (b : Basis κ ℝ E) (a : M)
    (w : cxNativeCoeffSections E M ∞ k) (y : E) (hy : y ∈ (chartAt E a).target)
    (v : Fin (k+2) → E) :
    let G := cxActualRealLiftChartForm E M b a w.val
    let H := fderiv ℝ (fderiv ℝ G) y
    ContinuousAlternatingMap.alternatizeUncurryFin
        (fderiv ℝ (fun z => ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ G z)) y) v =
      ∑ (i : Fin (k+1)), ∑ j ≥ i,
        (-1 : ℤ) ^ (i+j : ℕ) •
          (H (v i.castSucc) (v j.succ) (j.removeNth (i.castSucc.removeNth v)) -
            H (v j.succ) (v i.castSucc) (j.removeNth (i.castSucc.removeNth v))) :=
  cx_actual_continuous_chart_d_twice_signed_pairs _
    ((cx_actual_real_lift_chart_norm_smooth E M b a w.val w.property).contDiffAt
      ((chartAt E a).open_target.mem_nhds hy)) v

theorem actual_twice_exterior_zero_in_every_true_chart (b : Basis κ ℝ E)
    (B : Basis ν ℂ (Cx E)) (a : M) (w : cxNativeCoeffSections E M ∞ k)
    (y : E) (hy : y ∈ (chartAt E a).target) :
    cxActualAtlasFormInChart E M a
      (cxActualNativeExteriorField E M (cxActualNativeSmoothExterior E M w)) y = 0 :=
  cx_actual_native_d_twice_chart_zero E M b B a w y hy

theorem actual_original_d_squared_field_zero (w : cxNativeCoeffSections E M ∞ k) :
    cxActualNativeExteriorField E M (cxActualNativeSmoothExterior E M w) = 0 :=
  congrArg (fun u : cxNativeCoeffSections E M ∞ (k+2) => u.val)
    (cx_actual_native_smooth_exterior_square_zero E M w)

theorem actual_original_d_squared_smooth_zero (w : cxNativeCoeffSections E M ∞ k) :
    cxActualNativeSmoothExterior E M (cxActualNativeSmoothExterior E M w) = 0 :=
  cx_actual_native_smooth_exterior_square_zero E M w

end

#print axioms actual_signed_double_pairs_of_original_norm_chart
#print axioms actual_twice_exterior_zero_in_every_true_chart
#print axioms actual_original_d_squared_field_zero
#print axioms actual_original_d_squared_smooth_zero

end ActualCannasCh14NativeExteriorSquareRAW
