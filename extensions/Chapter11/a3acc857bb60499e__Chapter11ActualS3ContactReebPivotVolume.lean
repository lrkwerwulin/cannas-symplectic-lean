import CannasHarness.Chapter11ActualS3ContactPlaneCoordinatePivot
import CannasHarness.Chapter11ActualContactRescalingSignedAlgebra

/-! The genuine finite-dimensional input for the original contact volume.
At a true nonzero covector pivot the transverse vector normalized by the
actual covector and the two actual kernel vectors form a signed volume
frame. Nonvanishing of the actual wedge, not a given Reeb, supplies its
nonzero horizontal area. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates
open Ch11OriginalVolumeContraction Ch11OriginalPositiveCoordinate
open scoped Manifold ContDiff

def actualContactReebPivotTransverse (l : Cov) (j : Fin 3) : X :=
  (l (coordinateBasis3 j))⁻¹ • coordinateBasis3 j

theorem actual_contact_reeb_pivot_transverse_unit
    (l : Cov) (j : Fin 3) (hj : l (coordinateBasis3 j) ≠ 0) :
    l (actualContactReebPivotTransverse l j) = 1 := by
  rw [actualContactReebPivotTransverse,map_smul,smul_eq_mul,inv_mul_cancel₀ hj]

theorem actual_contact_reeb_pivot_frame_volume
    (l : Cov) (j : Fin 3) :
    actualStandard3Volume ![actualContactReebPivotTransverse l j,
      actualContactPivotVector l j 0,actualContactPivotVector l j 1] =
      (-1 : ℝ)^j.val * (l (coordinateBasis3 j))⁻¹ := by
  rw [actual_standard3_volume_eq_det,Matrix.det_fin_three]
  fin_cases j <;>
    norm_num [actualContactReebPivotTransverse,actualContactPivotVector,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,
      Matrix.vecHead,Matrix.vecTail,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
      coordinate_basis3_apply,Fin.succAbove,← Fin.val_eq_val]
  intro h
  exact False.elim ((by decide : ¬ (2 : ℕ) ≤ 1) (show (2 : ℕ) ≤ 1 from h))

theorem actual_contact_reeb_model_wedge_is_same_topological_wedge (l : Cov) (B : AltTwo) :
    actualWedgeOneTwo3 l B = actualTopologicalWedgeOneTwo l B := by
  apply ContinuousAlternatingMap.ext
  intro u
  rw [actualWedgeOneTwo3,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    actual_topological_wedge_one_two_omitted_slots]
  rfl

theorem actual_contact_reeb_pivot_area_eq_signed_volume_coefficient
    (l : Cov) (B : AltTwo) (j : Fin 3) (hj : l (coordinateBasis3 j) ≠ 0) :
    B ![actualContactPivotVector l j 0,actualContactPivotVector l j 1] =
      (actualWedgeOneTwo3 l B coordinateBasis3) *
        ((-1 : ℝ)^j.val * (l (coordinateBasis3 j))⁻¹) := by
  let T := actualContactReebPivotTransverse l j
  let E := actualContactPivotVector l j
  have hT : l T = 1 := actual_contact_reeb_pivot_transverse_unit l j hj
  have hE (i : Fin 2) : l (E i) = 0 := actual_contact_pivot_vector_lies_in_kernel l j hj i
  have hSlot : actualWedgeOneTwo3 l B ![T,E 0,E 1] = B ![E 0,E 1] := by
    rw [actual_contact_reeb_model_wedge_is_same_topological_wedge,
      actual_topological_one_two_three_literal_slots]
    change l T * B ![E 0,E 1] - l (E 0) * B ![T,E 1] + l (E 1) * B ![T,E 0] = _
    rw [hT,hE,hE,one_mul,zero_mul,zero_mul,sub_zero,add_zero]
  have hVol := actual_top3_form_eq_coefficient_times_standard_volume (actualWedgeOneTwo3 l B)
  calc
    B ![E 0,E 1] = actualWedgeOneTwo3 l B ![T,E 0,E 1] := hSlot.symm
    _ = (actualWedgeOneTwo3 l B coordinateBasis3) * actualStandard3Volume ![T,E 0,E 1] :=
      congrArg (fun A : Top3 => A ![T,E 0,E 1]) hVol
    _ = _ := by rw [actual_contact_reeb_pivot_frame_volume]

theorem actual_contact_reeb_pivot_area_nonzero_of_model_wedge
    (l : Cov) (B : AltTwo) (j : Fin 3) (hj : l (coordinateBasis3 j) ≠ 0)
    (hμ : actualWedgeOneTwo3 l B ≠ 0) :
    B ![actualContactPivotVector l j 0,actualContactPivotVector l j 1] ≠ 0 := by
  have hC : actualWedgeOneTwo3 l B coordinateBasis3 ≠ 0 := by
    intro h
    apply hμ
    exact (actual_top3_form_eq_coefficient_times_standard_volume (actualWedgeOneTwo3 l B)).trans
      (by rw [h,zero_smul])
  rw [actual_contact_reeb_pivot_area_eq_signed_volume_coefficient l B j hj]
  exact mul_ne_zero hC (mul_ne_zero (pow_ne_zero _ (by norm_num)) (inv_ne_zero hj))

theorem actual_contact_reeb_pivot_exists_of_model_wedge
    (l : Cov) (B : AltTwo) (hμ : actualWedgeOneTwo3 l B ≠ 0) :
    ∃ j : Fin 3, l (coordinateBasis3 j) ≠ 0 := by
  by_contra h
  have hZero : l = 0 := by
    have hl : l.toLinearMap = (0 : X →ₗ[ℝ] ℝ) := by
      apply coordinateBasis3.ext
      intro j
      change l (coordinateBasis3 j) = 0
      by_contra hj
      exact h ⟨j,hj⟩
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun m : X →ₗ[ℝ] ℝ => m v) hl
  apply hμ
  rw [actual_contact_reeb_model_wedge_is_same_topological_wedge,hZero]
  apply ContinuousAlternatingMap.ext
  intro u
  simp only [actual_topological_one_two_three_literal_slots,zero_apply,
    zero_mul,sub_zero,add_zero]
  rfl

#print axioms actual_contact_reeb_pivot_transverse_unit
#print axioms actual_contact_reeb_pivot_frame_volume
#print axioms actual_contact_reeb_pivot_area_eq_signed_volume_coefficient
#print axioms actual_contact_reeb_pivot_area_nonzero_of_model_wedge
#print axioms actual_contact_reeb_pivot_exists_of_model_wedge

end CannasHarness.Smooth.Ch11ActualS3NativeTangent
