import CannasHarness.Chapter11ActualCharacteristicDeterminantLinkHomotopy
import Mathlib.Topology.Order.ProjIcc

/-! At an actual nondegenerate native characteristic zero of the original
surface, join the genuine nonlinear link to its actual linearization and
then through invertible maps to the literal determinant-labelled normal
form. The same single positive-radius window works for the whole family. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8400000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Set unitInterval Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates
open scoped ContDiff Manifold

local notation "P" => ActualSurfaceCoord
local notation "L" => ActualSurfaceUnitLink
local notation "I₂" => 𝓘(ℝ, ActualSurfaceCoord)
local notation "I₃" => 𝓘(ℝ, X)

local instance ch11CharacteristicDeterminantLink_chartedSpace : ChartedSpace X S3 :=
  actualS3TwoChartedSpace
local instance ch11CharacteristicDeterminantLink_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

def actualSurfaceDeterminantLinkStageJoin : I := ⟨1/2,by constructor <;> norm_num⟩

theorem actual_surface_nonlinear_link_joins_actual_determinant_normal_form
    {W : P → P} {U : Set P} {x : P} {hD : (fderiv ℝ W x).det ≠ 0}
    (M : ActualSurfaceCharacteristicLinearizationLink W U x hD) :
    ∃ H : ActualSurfaceLinkFamily M.radius,
      (∀ (r : ActualSurfaceLinkRadii M.radius) (p : L), (H (0,(r,p)) : P) =
        actualSurfaceLinkNormalize (W (x + (r : ℝ) • (p : P)))) ∧
      (∀ (r : ActualSurfaceLinkRadii M.radius) (p : L),
        H (actualSurfaceDeterminantLinkStageJoin,(r,p)) =
          actualSurfaceNormalizedLinearLinkHomeomorph ((fderiv ℝ W x).toContinuousLinearEquivOfDetNeZero hD) p) ∧
      (∀ (r : ActualSurfaceLinkRadii M.radius) (p : L), (H (1,(r,p)) : P) =
        actualSurfaceSignedLinkRepresentative (fderiv ℝ W x) (p : P)) := by
  let D := fderiv ℝ W x
  let A := actualSurfaceSignedColumnLinkHomotopy D hD
  let B := I × (ActualSurfaceLinkRadii M.radius × L)
  let d : B → ℝ := fun b => (b.1 : ℝ)
  let F : B → I := fun b => projIcc (0 : ℝ) 1 zero_le_one (1-2*d b)
  let G : B → I := fun b => projIcc (0 : ℝ) 1 zero_le_one (2*d b-1)
  have hd : Continuous d := continuous_subtype_val.comp continuous_fst
  have hF : Continuous F := continuous_projIcc.comp (continuous_const.sub (continuous_const.mul hd))
  have hG : Continuous G := continuous_projIcc.comp ((continuous_const.mul hd).sub continuous_const)
  let f : B → L := fun b => M.joint_map (F b,b.2)
  let g : B → L := fun b => A (G b,b.2.2)
  have hf : Continuous f := M.joint_map.continuous.comp (hF.prodMk continuous_snd)
  have hg : Continuous g := A.continuous.comp (hG.prodMk (continuous_snd.comp continuous_snd))
  have hF0 (b : B) (h : d b = 1/2) : F b = 0 := by
    apply projIcc_eq_zero.mpr
    rw [h]
    norm_num
  have hG0 (b : B) (h : d b = 1/2) : G b = 0 := by
    apply projIcc_eq_zero.mpr
    rw [h]
    norm_num
  have hMatch (b : B) (h : d b = 1/2) : f b = g b := by
    change M.joint_map (F b,b.2) = A (G b,b.2.2)
    rw [hF0 b h,hG0 b h]
    exact (M.linear_endpoint b.2.1 b.2.2).trans
      (actual_surface_signed_column_homotopy_starts_at_actual_linearization D hD b.2.2).symm
  have hC : Continuous (fun b : B => if d b ≤ 1/2 then f b else g b) :=
    hf.if (fun b hb => hMatch b (frontier_le_subset_eq hd continuous_const hb)) hg
  let H : ActualSurfaceLinkFamily M.radius := ⟨fun b => if d b ≤ 1/2 then f b else g b,hC⟩
  refine ⟨H,?_,?_,?_⟩
  · intro r p
    have h : d (0,(r,p)) ≤ 1/2 := by change (0 : ℝ) ≤ 1/2; norm_num
    have hT : F (0,(r,p)) = 1 := by
      apply projIcc_eq_one.mpr
      change (1 : ℝ) ≤ 1-2*0
      norm_num
    have he : H (0,(r,p)) = f (0,(r,p)) := by
      change (if d (0,(r,p)) ≤ 1/2 then f (0,(r,p)) else g (0,(r,p))) = _
      rw [if_pos h]
    rw [he]
    change (M.joint_map (F (0,(r,p)),(r,p)) : P) = _
    rw [hT]
    exact M.original_endpoint r p
  · intro r p
    let b : B := (actualSurfaceDeterminantLinkStageJoin,(r,p))
    have hm : d b = 1/2 := rfl
    change (if d b ≤ 1/2 then f b else g b) = _
    rw [if_pos hm.le]
    change M.joint_map (F b,(r,p)) = _
    rw [hF0 b hm]
    exact M.linear_endpoint r p
  · intro r p
    have h : ¬ d (1,(r,p)) ≤ 1/2 := by change ¬ (1 : ℝ) ≤ 1/2; norm_num
    have hT : G (1,(r,p)) = 1 := by
      apply projIcc_eq_one.mpr
      change (1 : ℝ) ≤ 2*1-1
      norm_num
    have he : H (1,(r,p)) = g (1,(r,p)) := by
      change (if d (1,(r,p)) ≤ 1/2 then f (1,(r,p)) else g (1,(r,p))) = _
      rw [if_neg h]
    rw [he]
    change (A (G (1,(r,p)),p) : P) = _
    rw [hT]
    exact actual_surface_signed_column_homotopy_ends_at_exact_diagonal D hD p

theorem actual_s3_characteristic_unit_links_join_literal_sign_models
    (α : NativeCotangentField) (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    {ι : P → S3} {U : Set P} (hU : IsOpen U)
    (hι : ContMDiffOn I₂ I₃ ∞ ι U) (s : ℝ) (hs : s^2 = 1)
    (hChart : MapsTo ι U (actualStereo s hs).source)
    {x : P} (hx : x ∈ U)
    (hZero : actualS3CharacteristicSurfaceGenerator α ι s hs x = 0)
    (hD : (fderiv ℝ (actualS3CharacteristicSurfaceGenerator α ι s hs) x).det ≠ 0) :
    let W := actualS3CharacteristicSurfaceGenerator α ι s hs
    let D := fderiv ℝ W x
    ∃ R : ℝ, 0<R ∧ (∀ v : P, ‖v‖ ≤ R → x+v ∈ U) ∧ ∃ H : ActualSurfaceLinkFamily R,
      (∀ (r : ActualSurfaceLinkRadii R) (p : L), (H (0,(r,p)) : P) =
        actualSurfaceLinkNormalize (W (x + (r : ℝ) • (p : P)))) ∧
      (∀ (r : ActualSurfaceLinkRadii R) (p : L),
        H (actualSurfaceDeterminantLinkStageJoin,(r,p)) =
          actualSurfaceNormalizedLinearLinkHomeomorph (D.toContinuousLinearEquivOfDetNeZero hD) p) ∧
      ((0<D.det → ∀ (r : ActualSurfaceLinkRadii R) (p : L), H (1,(r,p)) = p) ∧
        (D.det<0 → ∀ (r : ActualSurfaceLinkRadii R) (p : L), (H (1,(r,p)) : P) = ![(p : P) 0,-(p : P) 1])) := by
  let W := actualS3CharacteristicSurfaceGenerator α ι s hs
  let D := fderiv ℝ W x
  obtain ⟨M⟩ := actual_s3_nondegenerate_original_characteristic_zero_has_true_normalized_link_homotopy
    α hα hU hι s hs hChart hx hZero hD
  obtain ⟨H,hStart,hJoin,hEnd⟩ := actual_surface_nonlinear_link_joins_actual_determinant_normal_form M
  refine ⟨M.radius,M.radius_pos,M.source_contains_closed_norm_window,H,hStart,hJoin,?_,?_⟩
  · intro h r p
    apply Subtype.ext
    exact (hEnd r p).trans (actual_surface_signed_link_representative_positive D h p)
  · intro h r p
    exact (hEnd r p).trans (actual_surface_signed_link_representative_negative D h p)

#print axioms actual_surface_nonlinear_link_joins_actual_determinant_normal_form
#print axioms actual_s3_characteristic_unit_links_join_literal_sign_models
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
