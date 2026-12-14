import CannasHarness.Chapter15ActualPositivePChartNegativeSlot
import CannasHarness.Chapter14ActualNativeScalarCauchyRiemann

/-!
# Negative derivative-slot vanishing is the actual coefficient CR relation

The eigenprojector is the genuine scalar-extended model J. Its
restriction to real lifts yields the exact half-sum on every true finite ordered tuple of
basis slots. Real tensor generation proves the converse.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1310000
noncomputable section

open Module
open scoped ContDiff Manifold TensorProduct
namespace CannasHarness.Chapter14ActualComplexification

section CR
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E]
variable {κ : Type*} [Fintype κ] {p : ℕ}

private theorem cx_actual_p_coefficient_half_sum_iff (a b : ℂ) :
    (1/2 : ℂ) * (a + Complex.I * b) = 0 ↔ b = Complex.I * a := by
  constructor
  · intro hz
    have h : a + Complex.I * b = 0 := (mul_eq_zero.mp hz).resolve_left (by norm_num)
    have h' : Complex.I * b = -a := add_left_cancel (h.trans (add_neg_cancel a).symm)
    calc
      b = (-Complex.I) * (Complex.I * b) := by
        rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      _ = _ := by rw [h', neg_mul_neg]
  · intro hb
    rw [hb, ← mul_assoc, Complex.I_mul_I, neg_one_mul, add_neg_cancel, mul_zero]

theorem cx_actual_p_negative_deriv_slot_coeff_eval (B : Basis κ ℂ (Cx E))
    (W : E → ActualAlt (Fin p) (Cx E)) (x : E)
    (hd : DifferentiableAt ℝ (fun y => cxActualAltCoeff B (W y)) x)
    (t : Fin p → κ) (u : E) :
    let D := fderiv ℝ (fun y => W y (fun i => B (t i))) x
    cxActualComplexAltSlotD B W x
      (cxProject (cxExtend E (cxAtlasModelJ E).toLinearMap) (-Complex.I) (realLift E u))
      (fun i => B (t i)) = (1/2 : ℂ) * (D u + Complex.I * D (Complex.I • u)) := by
  intro D
  let J := cxAtlasModelJ E
  let A := cxExtend E J.toLinearMap
  let T := cxActualComplexAltSlotD B W x
  have h0 : T (realLift E u) (fun i => B (t i)) = D u :=
    cx_actual_complex_alt_slot_D_eval_real_lift B W x hd u (fun i => B (t i))
  have hi : T (realLift E (J u)) (fun i => B (t i)) = D (Complex.I • u) :=
    cx_actual_complex_alt_slot_D_eval_real_lift B W x hd (J u) (fun i => B (t i))
  change T (cxProject A (-Complex.I) (realLift E u)) (fun i => B (t i)) = _
  rw [cx_project_minus_I]
  change T ((1/2 : ℂ) • (realLift E u + Complex.I •
    cxExtend E J.toLinearMap (realLift E u))) (fun i => B (t i)) = _
  rw [cx_extend_real_lift, map_smul, map_add, map_smul]
  simp only [AlternatingMap.smul_apply, AlternatingMap.add_apply, smul_eq_mul, h0]
  change (1/2 : ℂ) * (D u + Complex.I * T (realLift E (J u)) (fun i => B (t i))) = _
  rw [hi]

theorem cx_actual_p_negative_deriv_slot_iff_CR (B : Basis κ ℂ (Cx E))
    (W : E → ActualAlt (Fin p) (Cx E)) (x : E)
    (hd : DifferentiableAt ℝ (fun y => cxActualAltCoeff B (W y)) x) :
    let A := cxExtend E (cxAtlasModelJ E).toLinearMap
    let T := cxActualComplexAltSlotD B W x
    (∀ q, q ∈ cxType A (-Complex.I) → T q = 0) ↔
    ∀ (t : Fin p → κ) (u : E),
      let D := fderiv ℝ (fun y => W y (fun i => B (t i))) x
      D (Complex.I • u) = Complex.I * D u := by
  intro A T
  have hA : ∀ v, A (A v) = -v :=
    cx_extend_square E (cxAtlasModelJ E).toLinearMap (cx_atlas_model_J_square E)
  constructor
  · intro h t u
    let q := cxProject A (-Complex.I) (realLift E u)
    have hq : q ∈ cxType A (-Complex.I) := (cx_type_mem_iff A (-Complex.I) q).mpr
      (cx_project_eigen A hA (-Complex.I) cx_neg_I_mul_neg_I (realLift E u))
    have H := cx_actual_p_negative_deriv_slot_coeff_eval E B W x hd t u
    change T q (fun i => B (t i)) = _ at H
    rw [h q hq, AlternatingMap.zero_apply] at H
    exact (cx_actual_p_coefficient_half_sum_iff _ _).mp H.symm
  · intro h
    have hl (u : E) : T (cxProject A (-Complex.I) (realLift E u)) = 0 := by
      apply cx_alt_eq_of_basis_tuple_eval B
      intro t
      change T (cxProject A (-Complex.I) (realLift E u)) (fun i => B (t i)) = 0
      exact (cx_actual_p_negative_deriv_slot_coeff_eval E B W x hd t u).trans
        ((cx_actual_p_coefficient_half_sum_iff _ _).mpr (h t u))
    have hP (v : Cx E) : T (cxProject A (-Complex.I) v) = 0 := by
      induction v using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul c u =>
        rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul]
        change c • T (cxProject A (-Complex.I) (realLift E u)) = 0
        rw [hl u, smul_zero]
      | add u v hu hv => rw [map_add,map_add,hu,hv,add_zero]
    intro q hq
    have hfix := cx_project_fix A (-Complex.I) cx_neg_I_mul_neg_I
      ((cx_type_mem_iff A (-Complex.I) q).mp hq)
    exact (congrArg T hfix).symm.trans (hP q)

end CR

#print axioms cx_actual_p_negative_deriv_slot_coeff_eval
#print axioms cx_actual_p_negative_deriv_slot_iff_CR

end CannasHarness.Chapter14ActualComplexification
