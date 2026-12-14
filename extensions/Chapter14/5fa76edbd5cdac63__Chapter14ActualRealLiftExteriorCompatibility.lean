import CannasHarness.Chapter14ActualNormSmoothRealLiftChartForm
import CannasHarness.Chapter14ActualSignedHessianCancellation
import CannasHarness.Chapter14ActualNativeSmoothExterior
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Actual chart exterior equals the continuous alternatized derivative

Derivative of the genuine norm-smooth real restriction can be evaluated
on the omitted fixed tuple. This exactly recovers the AV signed formula.
The same BA global output therefore has this continuous chart readout.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1140000
noncomputable section

open ChartedSpace Module Set
open scoped ContDiff Manifold TensorProduct BigOperators
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
variable {κ ν : Type*} [Fintype κ] [Fintype ν] {k : ℕ}

theorem cx_actual_chart_exterior_real_lift_alternatize (b : Basis κ ℝ E)
    (B : Basis ν ℂ (Cx E)) (a : M) (w : cxNativeAltField E M k)
    (hw : cxNativeAtlasCoeffRegular E M ∞ w) {y : E} (hy : y ∈ (chartAt E a).target) :
    cxActualAltRealLiftContinuous b (cxActualChartSignedExterior E M B a w y) =
      ContinuousAlternatingMap.alternatizeUncurryFin
        (fderiv ℝ (cxActualRealLiftChartForm E M b a w) y) := by
  let g := cxActualRealLiftChartForm E M b a w
  have hd : DifferentiableAt ℝ g y :=
    ((cx_actual_real_lift_chart_norm_smooth E M b a w hw).contDiffAt
      ((chartAt E a).open_target.mem_nhds hy)).differentiableAt (by simp)
  ext v
  rw [cx_actual_alt_real_lift_continuous_apply,
    cx_actual_chart_signed_exterior_real_lift_formula E M B a w hw hy v,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [cx_actual_integer_signed_smul_into_complex]
  apply congrArg (fun z : ℂ => (-1 : ℂ)^i.val * z)
  exact fderiv_continuousAlternatingMap_apply_const_apply hd (i.removeNth v) (v i)

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

theorem cx_actual_native_d_chart_real_lift_alternatize (b : Basis κ ℝ E)
    (B : Basis ν ℂ (Cx E)) (a : M) (w : cxNativeCoeffSections E M ∞ k) :
    EqOn (cxActualRealLiftChartForm E M b a (cxActualNativeSmoothExterior E M w).val)
      (fun y => ContinuousAlternatingMap.alternatizeUncurryFin
        (fderiv ℝ (cxActualRealLiftChartForm E M b a w.val) y))
      (chartAt E a).target := by
  intro y hy
  change cxActualAltRealLiftContinuous b
      (cxActualAtlasFormInChart E M a (cxActualNativeSmoothExterior E M w).val y) = _
  rw [cx_actual_smooth_exterior_true_chart E M B a w y hy]
  exact cx_actual_chart_exterior_real_lift_alternatize E M b B a w.val w.property hy

end

#print axioms cx_actual_chart_exterior_real_lift_alternatize
#print axioms cx_actual_native_d_chart_real_lift_alternatize

end CannasHarness.Chapter14ActualComplexification
