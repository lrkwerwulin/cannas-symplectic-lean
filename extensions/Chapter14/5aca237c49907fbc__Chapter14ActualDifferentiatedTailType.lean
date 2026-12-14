import CannasHarness.Chapter14ActualComplexAltDerivativeSlot
import CannasHarness.Chapter14ActualRealTangentPullback

/-!
# Differentiating the literal finite table of an actual pure type

For a fixed model J, the agreed AQ/AR type projector is a constant complex
linear map. Its composite with the exact coefficient codec is continuous.
The derivative of a field fixed locally by that projector has the same
pure type in its original alternating slots, also on complex first slots.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 980000
noncomputable section

open Module Filter
open scoped TensorProduct ContDiff BigOperators Topology
namespace CannasHarness.Chapter14ActualComplexification

section FixedType
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v) {k : ℕ}

theorem cx_actual_type_projection_eq_self_iff (p : Fin (k+1))
    (w : ActualAlt (Fin k) (Cx E)) :
    cxNativeTypeProjection E J hJ p w = w ↔ w ∈ cxNativeExactGrade E J p := by
  classical
  constructor
  · intro h
    rw [← h, cx_native_type_projection_apply]
    exact (cxNativeGradeDecomposition E J k hJ w p).property
  · intro hw
    let a : cxNativeGradeFamily E J k := Pi.single p ⟨w,hw⟩
    have ha : (cxNativeGradeDecomposition E J k hJ).symm a = w := by
      rw [cx_native_grade_decomposition_inverse]
      rw [Fintype.sum_eq_single p]
      · simp [a]
      · intro r hr
        have h0 : a r = 0 := by unfold a; rw [Pi.single_eq_of_ne hr]
        rw [h0, Submodule.coe_zero]
    have hA : cxNativeGradeDecomposition E J k hJ w = a := by
      rw [← ha, LinearEquiv.apply_symm_apply]
    rw [cx_native_type_projection_apply, hA]
    simp [a]

variable {κ : Type*} [Fintype κ]

theorem cx_actual_derivative_real_tail_fixed (b : Basis κ ℂ (Cx E))
    (p : Fin (k+1)) (w : E → ActualAlt (Fin k) (Cx E)) (x u : E)
    (hx : DifferentiableAt ℝ (fun y => cxActualAltCoeff b (w y)) x)
    (ht : ∀ᶠ y in 𝓝 x, w y ∈ cxNativeExactGrade E J p) :
    let z := cxActualAltDecode b (cxActualAltTableDerivative b w x u)
    cxNativeTypeProjection E J hJ p z = z := by
  let F := fun y => cxActualAltCoeff b (w y)
  let P := cxNativeTypeProjection E J hJ p
  let Q := ((cxActualAltCoeff b).comp (P.comp (cxActualAltDecode b))).toContinuousLinearMap.restrictScalars ℝ
  let D := cxActualAltTableDerivative b w x
  have hq : (Q : ((Fin k → κ) → ℂ) → ((Fin k → κ) → ℂ)) ∘ F =ᶠ[𝓝 x] F := by
    filter_upwards [ht] with y hy
    change cxActualAltCoeff b (P (cxActualAltDecode b (cxActualAltCoeff b (w y)))) =
      cxActualAltCoeff b (w y)
    rw [cx_actual_alt_decode_left_inverse, (cx_actual_type_projection_eq_self_iff E J hJ p (w y)).mpr hy]
  have h0 : HasFDerivAt ((Q : ((Fin k → κ) → ℂ) → ((Fin k → κ) → ℂ)) ∘ F)
      (Q.comp D) x := Q.hasFDerivAt.comp x hx.hasFDerivAt
  have h1 : HasFDerivAt F (Q.comp D) x := hq.hasFDerivAt_iff.mp h0
  have h := (DFunLike.congr_fun h1.fderiv u).symm
  change cxActualAltCoeff b (P (cxActualAltDecode b (D u))) = D u at h
  exact cx_actual_alt_coeff_injective b
    (h.trans (cx_actual_alt_derivative_table_valid b w x hx u).symm)

theorem cx_actual_derivative_complex_tail_fixed (b : Basis κ ℂ (Cx E))
    (p : Fin (k+1)) (w : E → ActualAlt (Fin k) (Cx E)) (x : E)
    (hx : DifferentiableAt ℝ (fun y => cxActualAltCoeff b (w y)) x)
    (ht : ∀ᶠ y in 𝓝 x, w y ∈ cxNativeExactGrade E J p) (z : Cx E) :
    cxNativeTypeProjection E J hJ p (cxActualComplexAltSlotD b w x z) =
      cxActualComplexAltSlotD b w x z := by
  refine TensorProduct.induction_on z ?_ ?_ ?_
  · simp only [map_zero]
  · intro c u
    rw [cx_actual_complex_alt_slot_D_tmul, map_smul,
      cx_actual_derivative_real_tail_fixed E J hJ b p w x u hx ht]
  · intro v u hv hu
    rw [map_add, map_add, hv, hu]

include hJ in
theorem cx_actual_derivative_complex_tail_grade (b : Basis κ ℂ (Cx E))
    (p : Fin (k+1)) (w : E → ActualAlt (Fin k) (Cx E)) (x : E)
    (hx : DifferentiableAt ℝ (fun y => cxActualAltCoeff b (w y)) x)
    (ht : ∀ᶠ y in 𝓝 x, w y ∈ cxNativeExactGrade E J p) (z : Cx E) :
    cxActualComplexAltSlotD b w x z ∈ cxNativeExactGrade E J p :=
  (cx_actual_type_projection_eq_self_iff E J hJ p _).mp
    (cx_actual_derivative_complex_tail_fixed E J hJ b p w x hx ht z)

end FixedType

#print axioms cx_actual_type_projection_eq_self_iff
#print axioms cx_actual_derivative_real_tail_fixed
#print axioms cx_actual_derivative_complex_tail_fixed
#print axioms cx_actual_derivative_complex_tail_grade

end CannasHarness.Chapter14ActualComplexification
