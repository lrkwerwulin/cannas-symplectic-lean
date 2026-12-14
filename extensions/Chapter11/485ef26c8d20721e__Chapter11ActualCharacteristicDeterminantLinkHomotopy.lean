import CannasHarness.Chapter11ActualCharacteristicActualInvertiblePlanePath
import CannasHarness.Chapter11ActualS3NativeCharacteristicLinearizationLink

/-! The genuine unit link receives a jointly continuous homotopy through
normalizations of actual invertible linear maps. The endpoint is literally
identity or reflection of the second actual coordinate, with no appeal
to a winding/index or a Euclidean norm. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7300000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open unitInterval

local notation "P" => ActualSurfaceCoord
local notation "e" => actualSurfaceBasis
local notation "L" => ActualSurfaceUnitLink
local notation "sgn" => actualSurfaceSignedDetScalar

def actualSurfaceSignedLinkRepresentative (D : P →L[ℝ] P) (z : P) : P :=
  ![z 0, sgn D * z 1]

theorem actual_surface_signed_link_representative_eq_end_columns (D : P →L[ℝ] P) (z : P) :
    actualSurfaceLinearColumns (e 0) (sgn D • e 1) z = actualSurfaceSignedLinkRepresentative D z := by
  rw [actual_surface_two_columns_apply]
  funext j
  fin_cases j
  · change z 0 * e 0 0 + z 1 * (sgn D * e 1 0) = z 0
    rw [actual_surface_basis_at_coordinate,actual_surface_basis_at_coordinate,
      if_pos rfl,if_neg (by decide : (0 : Fin 2) ≠ 1)]
    ring
  · change z 0 * e 0 1 + z 1 * (sgn D * e 1 1) = sgn D * z 1
    rw [actual_surface_basis_at_coordinate,actual_surface_basis_at_coordinate,
      if_neg (by decide : (1 : Fin 2) ≠ 0),if_pos rfl]
    ring

theorem actual_surface_signed_link_representative_norm (D : P →L[ℝ] P) (z : P) :
    ‖actualSurfaceSignedLinkRepresentative D z‖ = ‖z‖ := by
  have hcoord (i : Fin 2) : ‖actualSurfaceSignedLinkRepresentative D z i‖ = ‖z i‖ := by
    fin_cases i
    · rfl
    · change ‖sgn D * z 1‖ = ‖z 1‖
      rw [actualSurfaceSignedDetScalar]
      split <;> simp
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2
    intro i
    rw [hcoord i]
    exact norm_le_pi_norm z i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (actualSurfaceSignedLinkRepresentative D z))).2
    intro i
    rw [← hcoord i]
    exact norm_le_pi_norm _ i

theorem actual_surface_signed_link_representative_positive (D : P →L[ℝ] P) (hD : 0 < D.det) (z : P) :
    actualSurfaceSignedLinkRepresentative D z = z := by
  funext j
  fin_cases j
  · rfl
  · change sgn D * z 1 = z 1
    rw [actualSurfaceSignedDetScalar,if_pos hD,one_mul]

theorem actual_surface_signed_link_representative_negative (D : P →L[ℝ] P) (hD : D.det < 0) (z : P) :
    actualSurfaceSignedLinkRepresentative D z = ![z 0,-z 1] := by
  funext j
  fin_cases j
  · rfl
  · change sgn D * z 1 = -(z 1)
    rw [actualSurfaceSignedDetScalar,if_neg (not_lt.mpr hD.le),neg_one_mul]

def actualSurfaceSignedColumnPathEquiv (D : P →L[ℝ] P) (hD : D.det ≠ 0) (t : I) : P ≃L[ℝ] P :=
  (actualSurfaceSignedColumnPath D t).toContinuousLinearEquivOfDetNeZero
    (actual_surface_signed_column_path_det_ne_zero D hD t)

def actualSurfaceSignedColumnLinkHomotopy (D : P →L[ℝ] P) (hD : D.det ≠ 0) : C(I × L,L) := by
  let F : I × L → P := fun x => actualSurfaceSignedColumnPath D x.1 (x.2 : P)
  have hF : Continuous F := ((actualSurfaceSignedColumnPath D).continuous.comp continuous_fst).clm_apply
    (continuous_subtype_val.comp continuous_snd)
  have hn (x : I × L) : F x ≠ 0 := by
    intro h
    let E := actualSurfaceSignedColumnPathEquiv D hD x.1
    apply actual_surface_link_vector_ne_zero x.2
    apply E.injective
    rw [map_zero]
    exact h
  have hG : Continuous (fun x => actualSurfaceLinkNormalize (F x)) :=
    ((continuous_norm.comp hF).inv₀ (fun x => norm_ne_zero_iff.mpr (hn x))).smul hF
  exact ⟨fun x => ⟨actualSurfaceLinkNormalize (F x),actual_surface_link_normalize_norm_one (hn x)⟩,
    hG.subtype_mk _⟩

theorem actual_surface_signed_column_homotopy_every_slice (D : P →L[ℝ] P) (hD : D.det ≠ 0)
    (t : I) (z : L) :
    actualSurfaceSignedColumnLinkHomotopy D hD (t,z) =
      actualSurfaceNormalizedLinearLinkHomeomorph (actualSurfaceSignedColumnPathEquiv D hD t) z := by
  apply Subtype.ext
  rfl

theorem actual_surface_signed_column_homotopy_starts_at_actual_linearization (D : P →L[ℝ] P)
    (hD : D.det ≠ 0) (z : L) :
    actualSurfaceSignedColumnLinkHomotopy D hD (0,z) =
      actualSurfaceNormalizedLinearLinkHomeomorph (D.toContinuousLinearEquivOfDetNeZero hD) z := by
  apply Subtype.ext
  change actualSurfaceLinkNormalize (actualSurfaceSignedColumnPath D 0 (z : P)) =
    actualSurfaceLinkNormalize (D (z : P))
  rw [actual_surface_signed_column_path_start]

theorem actual_surface_signed_column_homotopy_ends_at_exact_diagonal (D : P →L[ℝ] P)
    (hD : D.det ≠ 0) (z : L) :
    (actualSurfaceSignedColumnLinkHomotopy D hD (1,z) : P) = actualSurfaceSignedLinkRepresentative D (z : P) := by
  change actualSurfaceLinkNormalize (actualSurfaceSignedColumnPath D 1 (z : P)) = _
  rw [actual_surface_signed_column_path_end,actual_surface_signed_link_representative_eq_end_columns,
    actualSurfaceLinkNormalize,actual_surface_signed_link_representative_norm,z.2,inv_one,one_smul]

#print axioms actual_surface_signed_link_representative_norm
#print axioms actual_surface_signed_link_representative_positive
#print axioms actual_surface_signed_link_representative_negative
#print axioms actualSurfaceSignedColumnLinkHomotopy
#print axioms actual_surface_signed_column_homotopy_every_slice
#print axioms actual_surface_signed_column_homotopy_starts_at_actual_linearization
#print axioms actual_surface_signed_column_homotopy_ends_at_exact_diagonal
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
