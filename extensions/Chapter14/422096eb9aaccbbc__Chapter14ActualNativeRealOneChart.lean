import CannasHarness.Chapter14ActualNormSmoothRealLiftChartForm
import CannasHarness.Chapter14ActualNativeOneFormNegativeReadout
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Norm-smooth true one-slot real readout

Use the actual norm-smooth real-lift restriction and the true
one-slot isometry. The resulting continuous linear functional is the
evaluation of the original complexified alternating field on real lifts.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1120000
noncomputable section

open ChartedSpace Module
open scoped ContDiff Manifold TensorProduct
namespace CannasHarness.Chapter14ActualComplexification

section Chart
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
variable {κ : Type*} [Fintype κ]

def cxActualRealLiftOneChart (B : Basis κ ℝ E) (a : M) (w : cxNativeAltField E M 1) (z : E) :
    E →L[ℝ] ℂ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ) (0 : Fin 1)).symm
    (cxActualRealLiftChartForm E M B a w z)

theorem cx_actual_real_lift_one_chart_eval (B : Basis κ ℝ E) (a : M)
    (w : cxNativeAltField E M 1) (z v : E) :
    cxActualRealLiftOneChart E M B a w z v =
      cxActualNativeOneValue E (cxActualAtlasFormInChart E M a w z) (realLift E v) := rfl

theorem cx_actual_real_lift_one_chart_norm_smooth (B : Basis κ ℝ E) (a : M)
    (w : cxNativeAltField E M 1) (hw : cxNativeAtlasCoeffRegular E M ∞ w) :
    ContDiffOn ℝ ∞ (cxActualRealLiftOneChart E M B a w) (chartAt E a).target := by
  let T := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ)
    (0 : Fin 1)).symm.toLinearIsometry.toContinuousLinearMap
  exact T.contDiff.comp_contDiffOn (cx_actual_real_lift_chart_norm_smooth E M B a w hw)

omit [FiniteDimensional ℝ E] in
theorem cx_actual_native_one_coeff_smooth_of_real_eval (w : cxNativeAltField E M 1)
    (h : ∀ (a : M) (v : E), ContDiffOn ℝ ∞
      (fun y => cxActualNativeOneValue E (cxActualAtlasFormInChart E M a w y) (realLift E v))
      (chartAt E a).target) : cxNativeAtlasCoeffRegular E M ∞ w := by
  have H (a : M) (q : Cx E) : ContDiffOn ℝ ∞
      (fun y => cxActualNativeOneValue E (cxActualAtlasFormInChart E M a w y) q)
      (chartAt E a).target := by
    induction q using TensorProduct.induction_on with
    | zero =>
      simp only [map_zero]
      exact contDiffOn_const
    | tmul c v =>
      rw [TensorProduct.tmul_eq_smul_one_tmul]
      change ContDiffOn ℝ ∞
        (fun y => cxActualNativeOneValue E (cxActualAtlasFormInChart E M a w y) (c • realLift E v))
        (chartAt E a).target
      simpa only [map_smul] using (h a v).const_smul c
    | add q r hq hr =>
      simpa only [map_add] using hq.add hr
  intro a u
  have hu : u = fun _ => u 0 := by
    funext j
    rw [Subsingleton.elim (α := Fin 1) j (0 : Fin 1)]
  rw [hu]
  exact H a (u 0)

end Chart

#print axioms cx_actual_real_lift_one_chart_norm_smooth
#print axioms cx_actual_native_one_coeff_smooth_of_real_eval

end CannasHarness.Chapter14ActualComplexification
