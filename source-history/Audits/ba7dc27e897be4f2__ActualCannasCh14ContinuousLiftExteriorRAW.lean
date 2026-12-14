import CannasHarness.Chapter14ActualRealLiftExteriorCompatibility

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000
noncomputable section

open ChartedSpace Module Set
open scoped ContDiff Manifold TensorProduct
namespace ActualCannasCh14ContinuousLiftExteriorRAW
open CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
variable {κ ν : Type*} [Fintype κ] [Fintype ν] {k : ℕ}

theorem actual_continuous_norm_readout (b : Basis κ ℝ E) (a : M)
    (w : cxNativeAltField E M k) (hw : cxNativeAtlasCoeffRegular E M ∞ w) :
    ContDiffOn ℝ ∞ (fun y =>
      (cxActualAltRealLiftContinuous b (cxActualAtlasFormInChart E M a w y) :
        E [⋀^Fin k]→L[ℝ] ℂ)) (chartAt E a).target :=
  cx_actual_real_lift_chart_norm_smooth E M b a w hw

theorem actual_lifted_evaluation (b : Basis κ ℝ E) (a : M)
    (w : cxNativeAltField E M k) (y : E) (v : Fin k → E) :
    cxActualRealLiftChartForm E M b a w y v =
      cxActualAtlasFormInChart E M a w y (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i) :=
  cx_actual_real_lift_chart_eval E M b a w y v

theorem actual_stock_operator_matches_signed_exterior (b : Basis κ ℝ E)
    (B : Basis ν ℂ (Cx E)) (a : M) (w : cxNativeAltField E M k)
    (hw : cxNativeAtlasCoeffRegular E M ∞ w) {y : E} (hy : y ∈ (chartAt E a).target) :
    cxActualAltRealLiftContinuous b (cxActualChartSignedExterior E M B a w y) =
      ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ
        (fun z => cxActualAltRealLiftContinuous b (cxActualAtlasFormInChart E M a w z)) y) :=
  cx_actual_chart_exterior_real_lift_alternatize E M b B a w hw hy

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

theorem actual_same_global_field_readout_of_d (b : Basis κ ℝ E)
    (B : Basis ν ℂ (Cx E)) (a : M) (w : cxNativeCoeffSections E M ∞ k) :
    EqOn (fun y => cxActualAltRealLiftContinuous b
        (cxActualAtlasFormInChart E M a (cxActualNativeExteriorField E M w) y))
      (fun y => ContinuousAlternatingMap.alternatizeUncurryFin
        (fderiv ℝ (fun z => cxActualAltRealLiftContinuous b
          (cxActualAtlasFormInChart E M a w.val z)) y))
      (chartAt E a).target :=
  cx_actual_native_d_chart_real_lift_alternatize E M b B a w

end

#print axioms actual_continuous_norm_readout
#print axioms actual_stock_operator_matches_signed_exterior
#print axioms actual_same_global_field_readout_of_d

end ActualCannasCh14ContinuousLiftExteriorRAW
