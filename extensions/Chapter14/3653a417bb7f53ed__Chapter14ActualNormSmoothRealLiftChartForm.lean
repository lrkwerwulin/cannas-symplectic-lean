import CannasHarness.Chapter14ActualComplexAltRealLiftRestriction
import CannasHarness.Chapter14ActualComplexAtlasSmoothCoefficients
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Actual real-lift chart form is smooth in the continuous alternating norm

Use the very same AY real-lift restriction and the actual AT determinant
coefficient codec. The finite coefficient domain gives a genuine
continuous linear decoder, and its composition is the actual chart
restriction, not merely a family of separately smooth evaluations.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1120000
noncomputable section

open ChartedSpace Module
open scoped ContDiff Manifold TensorProduct
namespace CannasHarness.Chapter14ActualComplexification

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {κ : Type*} [Fintype κ] {k : ℕ}

def cxActualRealLiftContinuousLinear (b : Basis κ ℝ E) :
    ActualAlt (Fin k) (Cx E) →ₗ[ℂ] E [⋀^Fin k]→L[ℝ] ℂ where
  toFun := cxActualAltRealLiftContinuous b
  map_add' w z := by
    ext v
    rfl
  map_smul' c w := by
    ext v
    rfl

def cxActualRealLiftDecodeContinuous (b : Basis κ ℝ E) :
    ((Fin k → κ) → ℂ) →L[ℝ] E [⋀^Fin k]→L[ℝ] ℂ := by
  letI : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
  exact (((cxActualRealLiftContinuousLinear b).comp
    (cxActualAltDecode (b.baseChange ℂ))).restrictScalars ℝ).toContinuousLinearMap

theorem cx_actual_real_lift_decode_encoded (b : Basis κ ℝ E) (w : ActualAlt (Fin k) (Cx E)) :
    cxActualRealLiftDecodeContinuous b (cxActualAltCoeff (b.baseChange ℂ) w) =
      cxActualAltRealLiftContinuous b w := by
  change cxActualAltRealLiftContinuous b (cxActualAltDecode (b.baseChange ℂ)
    (cxActualAltCoeff (b.baseChange ℂ) w)) = _
  rw [cx_actual_alt_decode_left_inverse (b.baseChange ℂ) w]

end

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
variable {κ : Type*} [Fintype κ] {k : ℕ}

def cxActualRealLiftChartForm (b : Basis κ ℝ E) (a : M) (w : cxNativeAltField E M k) (y : E) :
    E [⋀^Fin k]→L[ℝ] ℂ :=
  cxActualAltRealLiftContinuous b (cxActualAtlasFormInChart E M a w y)

theorem cx_actual_real_lift_chart_eval (b : Basis κ ℝ E) (a : M) (w : cxNativeAltField E M k)
    (y : E) (v : Fin k → E) :
    cxActualRealLiftChartForm E M b a w y v =
      cxActualAtlasFormInChart E M a w y (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i) := rfl

theorem cx_actual_real_lift_chart_norm_smooth (b : Basis κ ℝ E) (a : M)
    (w : cxNativeAltField E M k) (hw : cxNativeAtlasCoeffRegular E M ∞ w) :
    ContDiffOn ℝ ∞ (cxActualRealLiftChartForm E M b a w) (chartAt E a).target := by
  have h := (cx_native_atlas_coeff_regular_iff E M ∞ (b.baseChange ℂ) w).mp hw a
  have H := (cxActualRealLiftDecodeContinuous (k := k) b).contDiff.comp_contDiffOn h
  exact H.congr (fun y _ => (cx_actual_real_lift_decode_encoded b
    (cxActualAtlasFormInChart E M a w y)).symm)

end

#print axioms cxActualRealLiftContinuousLinear
#print axioms cxActualRealLiftDecodeContinuous
#print axioms cx_actual_real_lift_decode_encoded
#print axioms cxActualRealLiftChartForm
#print axioms cx_actual_real_lift_chart_norm_smooth

end CannasHarness.Chapter14ActualComplexification
