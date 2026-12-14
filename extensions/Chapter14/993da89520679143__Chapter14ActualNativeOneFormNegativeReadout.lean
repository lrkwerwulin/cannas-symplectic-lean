import CannasHarness.Chapter14ActualNativeZeroScalarReadout

/-!
# Actual (0,1) projection on the native one-form chart

On the one input slot, the genuine type projection preserves the form
on the negative eigenspace and annihilates it on the positive eigenspace.
Using the actual tensor lift therefore gives the literal half-sum formula.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1110000
noncomputable section

open Module
open scoped TensorProduct
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v)

def cxActualNativeOneValue (w : ActualAlt (Fin 1) (Cx E)) : Cx E →ₗ[ℂ] ℂ :=
  (AlternatingMap.ofSubsingleton ℂ (Cx E) ℂ (0 : Fin 1)).symm w

theorem cx_actual_native_negative_one_value (w : ActualAlt (Fin 1) (Cx E)) (z : Cx E) :
    cxActualNativeOneValue E (cxNativeTypeProjection E J hJ (0 : Fin 2) w) z =
      cxActualNativeOneValue E w (cxProject (cxExtend E J.toLinearMap) (-Complex.I) z) := by
  let A := cxExtend E J.toLinearMap
  let z₁ := cxProject A Complex.I z
  let z₀ := cxProject A (-Complex.I) z
  let P := cxNativeTypeProjection E J hJ (0 : Fin 2)
  have h₁ : z₁ ∈ cxType A Complex.I :=
    (cx_type_mem_iff A Complex.I z₁).mpr
      (cx_project_eigen A (cx_extend_square E J.toLinearMap hJ) Complex.I Complex.I_mul_I z)
  have h₀ : z₀ ∈ cxType A (-Complex.I) :=
    (cx_type_mem_iff A (-Complex.I) z₀).mpr
      (cx_project_eigen A (cx_extend_square E J.toLinearMap hJ) (-Complex.I) cx_neg_I_mul_neg_I z)
  have hp : cxActualNativeOneValue E (P w) z₁ = 0 :=
    cx_native_exact_grade_wrong_count E J (0 : Fin 2)
      (fun _ => z₁) Finset.univ (fun _ _ => h₁) (by simp) (by simp)
      (cxNativeGradeDecomposition E J 1 hJ w 0).property
  have hm : cxActualNativeOneValue E (P w) z₀ = cxActualNativeOneValue E w z₀ :=
    cx_native_projected_grade_matches_true_type_tuple E J 1 hJ w (0 : Fin 2)
      (fun _ => z₀) ∅ (by simp) (by simp) (fun _ _ => h₀)
  have hs : z₁ + z₀ = z := cx_project_sum A Complex.I z
  have hr := (cxActualNativeOneValue E (P w)).map_add z₁ z₀
  rw [hs,hp,hm,zero_add] at hr
  exact hr

theorem cx_actual_native_negative_one_real_lift (w : ActualAlt (Fin 1) (Cx E)) (v : E) :
    cxActualNativeOneValue E (cxNativeTypeProjection E J hJ (0 : Fin 2) w) (realLift E v) =
      (1/2 : ℂ) * (cxActualNativeOneValue E w (realLift E v) +
        Complex.I * cxActualNativeOneValue E w (realLift E (J v))) := by
  rw [cx_actual_native_negative_one_value E J hJ, cx_project_minus_I, cx_extend_real_lift]
  simp only [map_smul, map_add, smul_eq_mul]
  rfl

end

#print axioms cxActualNativeOneValue
#print axioms cx_actual_native_negative_one_value
#print axioms cx_actual_native_negative_one_real_lift

end CannasHarness.Chapter14ActualComplexification
