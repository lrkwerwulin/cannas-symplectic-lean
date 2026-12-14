import CannasHarness.Chapter11ActualSurfaceCharacteristicCoordinate
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.UnitInterval

/-! A genuine quantitative homotopy estimate at a nondegenerate
surface zero. The actual derivative remainder on a fixed closed
punctured neighbourhood is smaller than half a true linear lower
bound from the inverse differential. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Set Filter Asymptotics unitInterval
open scoped Topology

def actualCharacteristicLinearizationBlend (W : ActualSurfaceCoord → ActualSurfaceCoord)
    (x : ActualSurfaceCoord) (D : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord)
    (s : ℝ) (v : ActualSurfaceCoord) : ActualSurfaceCoord :=
  D v + s • (W (x+v) - D v)

theorem actual_characteristic_linearization_blend_at_zero
    (W : ActualSurfaceCoord → ActualSurfaceCoord) (x : ActualSurfaceCoord)
    (D : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord) (v : ActualSurfaceCoord) :
    actualCharacteristicLinearizationBlend W x D 0 v = D v := by
  rw [actualCharacteristicLinearizationBlend,zero_smul,add_zero]

theorem actual_characteristic_linearization_blend_at_one
    (W : ActualSurfaceCoord → ActualSurfaceCoord) (x : ActualSurfaceCoord)
    (D : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord) (v : ActualSurfaceCoord) :
    actualCharacteristicLinearizationBlend W x D 1 v = W (x+v) := by
  rw [actualCharacteristicLinearizationBlend,one_smul,add_comm,sub_add_cancel]

def actualSurfaceLinearCofactorBound (D : ActualSurfaceCoord ≃L[ℝ] ActualSurfaceCoord) : ℝ :=
  (‖D.symm.toContinuousLinearMap‖+1)⁻¹

theorem actual_surface_linear_cofactor_bound_pos (D : ActualSurfaceCoord ≃L[ℝ] ActualSurfaceCoord) :
    0 < actualSurfaceLinearCofactorBound D :=
  inv_pos.mpr (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one)

theorem actual_surface_linear_lower_bound_from_its_true_inverse
    (D : ActualSurfaceCoord ≃L[ℝ] ActualSurfaceCoord) (v : ActualSurfaceCoord) :
    actualSurfaceLinearCofactorBound D * ‖v‖ ≤ ‖D v‖ := by
  have hp : 0 < ‖D.symm.toContinuousLinearMap‖+1 :=
    add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have h := D.symm.toContinuousLinearMap.le_opNorm (D v)
  change ‖D.symm (D v)‖ ≤ ‖D.symm.toContinuousLinearMap‖ * ‖D v‖ at h
  rw [D.symm_apply_apply] at h
  have hu : ‖v‖ ≤ ‖D v‖ * (‖D.symm.toContinuousLinearMap‖+1) := by
    have hm : ‖D.symm.toContinuousLinearMap‖ * ‖D v‖ ≤
        (‖D.symm.toContinuousLinearMap‖+1) * ‖D v‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    rw [mul_comm (‖D v‖)]
    exact h.trans hm
  rw [actualSurfaceLinearCofactorBound,← div_eq_inv_mul]
  exact (div_le_iff₀ hp).2 hu

theorem actual_characteristic_linearization_blend_norm_lower_bound
    (W : ActualSurfaceCoord → ActualSurfaceCoord) (x : ActualSurfaceCoord)
    (D : ActualSurfaceCoord ≃L[ℝ] ActualSurfaceCoord) (s : I) (v : ActualSurfaceCoord)
    (hA : ‖W (x+v)-D v‖ ≤ (actualSurfaceLinearCofactorBound D / 2) * ‖v‖) :
    (actualSurfaceLinearCofactorBound D / 2) * ‖v‖ ≤
      ‖actualCharacteristicLinearizationBlend W x D.toContinuousLinearMap s v‖ := by
  let H := actualCharacteristicLinearizationBlend W x D.toContinuousLinearMap s v
  let A := W (x+v)-D v
  let c := actualSurfaceLinearCofactorBound D
  have hLow : c * ‖v‖ ≤ ‖D v‖ := actual_surface_linear_lower_bound_from_its_true_inverse D v
  have hCancel : H-(s : ℝ) • A = D v := by
    change (D v + (s : ℝ) • A) - (s : ℝ) • A = D v
    exact add_sub_cancel_right _ _
  have hTri : ‖D v‖ ≤ ‖H‖ + ‖(s : ℝ) • A‖ := by
    rw [← hCancel]
    exact norm_sub_le _ _
  have hS : ‖(s : ℝ) • A‖ ≤ ‖A‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg s.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) s.2.2
  have h := hLow.trans (hTri.trans (add_le_add (le_refl ‖H‖) (hS.trans hA)))
  change c / 2 * ‖v‖ ≤ ‖H‖
  linarith only [h]

theorem actual_surface_characteristic_has_fixed_linearization_window
    {W : ActualSurfaceCoord → ActualSurfaceCoord} {U : Set ActualSurfaceCoord}
    (hU : IsOpen U) {x : ActualSurfaceCoord} (hx : x ∈ U)
    (hW : DifferentiableAt ℝ W x) (hZero : W x = 0)
    (hDet : (fderiv ℝ W x).det ≠ 0) :
    let D := (fderiv ℝ W x).toContinuousLinearEquivOfDetNeZero hDet
    ∃ r : ℝ, 0 < r ∧ ∀ v : ActualSurfaceCoord, ‖v‖ ≤ r →
      x+v ∈ U ∧ ∀ s : I, (actualSurfaceLinearCofactorBound D / 2) * ‖v‖ ≤
        ‖actualCharacteristicLinearizationBlend W x (fderiv ℝ W x) s v‖ := by
  let D := (fderiv ℝ W x).toContinuousLinearEquivOfDetNeZero hDet
  let c := actualSurfaceLinearCofactorBound D
  have hD : HasFDerivAt W (D : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord) x := by
    rw [show (D : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord) = fderiv ℝ W x from
      (fderiv ℝ W x).coe_toContinuousLinearEquivOfDetNeZero hDet]
    exact hW.hasFDerivAt
  have hLittle := hasFDerivAt_iff_isLittleO_nhds_zero.mp hD
  have hc : 0<c := actual_surface_linear_cofactor_bound_pos D
  have he := hLittle.bound (show 0<c/2 by positivity)
  obtain ⟨δ,hδ,hδb⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let r := min δ ε / 2
  have hmin : 0 < min δ ε := lt_min hδ hε
  have hr : 0<r := div_pos hmin zero_lt_two
  have hrδ : r < δ := (half_lt_self hmin).trans_le (min_le_left δ ε)
  have hrε : r < ε := (half_lt_self hmin).trans_le (min_le_right δ ε)
  refine ⟨r,hr,?_⟩
  intro v hv
  have hvδ : v ∈ Metric.ball (0 : ActualSurfaceCoord) δ := by
    rw [Metric.mem_ball,dist_zero_right]
    exact hv.trans_lt hrδ
  have hvε : x + v ∈ Metric.ball x ε := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact hv.trans_lt hrε
  refine ⟨hεU hvε,?_⟩
  intro s
  have hA := hδb hvδ
  change ‖W (x+v)-W x-D v‖ ≤ (c/2)*‖v‖ at hA
  rw [hZero,sub_zero] at hA
  have h := actual_characteristic_linearization_blend_norm_lower_bound W x D s v hA
  rwa [show D.toContinuousLinearMap = fderiv ℝ W x from
    (fderiv ℝ W x).coe_toContinuousLinearEquivOfDetNeZero hDet] at h

#print axioms actual_surface_linear_lower_bound_from_its_true_inverse
#print axioms actual_characteristic_linearization_blend_norm_lower_bound
#print axioms actual_surface_characteristic_has_fixed_linearization_window
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
