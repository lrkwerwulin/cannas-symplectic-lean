import CannasHarness.Chapter11ActualS3NativeContactReebField
import CannasHarness.Chapter11ActualS3ConformalReebSmoothPivotFormula
import CannasHarness.Chapter11ActualS3NativeVectorSectionAtlasBridge

/-! Smooth original Reeb for the literal p.66 contact-volume datum,
with no supplied unit field, auxiliary volume contraction, or old Reeb.
Every open patch uses its true covector pivot and the genuine signed
derivative; the field is the same intrinsic section on both charts. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11OriginalVolumeContraction
open Set Filter
open scoped Topology Manifold ContDiff
local notation "I₃" => 𝓘(ℝ, X)

local instance ch11NativeContactReebSmooth_chartedSpace : ChartedSpace X S3 :=
  actualS3TwoChartedSpace
local instance ch11NativeContactReebSmooth_isManifold : IsManifold I₃ ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

theorem actual_s3_native_contact_reeb_pivot_chart_smooth
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (hB : ActualS3NativeCovectorHasTrueExterior α B)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) :
    ContDiffOn ℝ ∞ (actualS3NativeContactReebPivotChart α B s hs j)
      (actualS3ContactPivotOpen α s hs j) := by
  let U := actualS3ContactPivotOpen α s hs j
  let A := actualS3NativeCovectorPullback α s hs
  let C := actualNativeAltStereoPullback B s hs
  let T : X → X := fun x => actualContactReebPivotTransverse (A x) j
  let E := actualS3ReebPivotVectorChart α s hs j
  let K := actualS3ReebPivotSignedAreaChart α B s hs j
  let F (i : Fin 2) : X → ℝ := fun x => -C x ![T x,E i x]
  have hAj : ContDiffOn ℝ ∞ (fun x => A x (coordinateBasis3 j)) U :=
    ((hα s hs).clm_apply (contDiff_const : ContDiff ℝ ∞ (fun _ : X => coordinateBasis3 j))).contDiffOn
  have hT : ContDiffOn ℝ ∞ T U :=
    (hAj.inv (fun _ hx => hx)).smul contDiffOn_const
  have hE (i : Fin 2) : ContDiffOn ℝ ∞ (E i) U :=
    actual_s3_contact_pivot_coordinate_field_smooth hα s hs j i
  have hK : ContDiffOn ℝ ∞ K U :=
    actual_s3_reeb_signed_pivot_area_is_smooth_on_true_patch α B hα hB s hs j
  have hKnonzero (x : X) (hx : x ∈ U) : K x ≠ 0 :=
    actual_contact_reeb_pivot_area_nonzero_of_model_wedge (A x) (C x) j hx
      (actual_s3_native_contact_reeb_true_model_wedge_nonzero α B hμ s hs x)
  have hDer : ContDiffOn ℝ ∞ (fderiv ℝ A) U :=
    ((hα s hs).fderiv_right (m := ∞) (by simp)).contDiffOn
  have hF (i : Fin 2) : ContDiffOn ℝ ∞ (F i) U := by
    have h1 : ContDiffOn ℝ ∞ (fun x => fderiv ℝ A x (T x) (E i x)) U :=
      (hDer.clm_apply hT).clm_apply (hE i)
    have h2 : ContDiffOn ℝ ∞ (fun x => fderiv ℝ A x (E i x) (T x)) U :=
      (hDer.clm_apply (hE i)).clm_apply hT
    refine ((h1.sub h2).neg).congr ?_
    intro x _
    change -C x ![T x,E i x] = -(fderiv ℝ A x (T x) (E i x) - fderiv ℝ A x (E i x) (T x))
    rw [show C = actualCoordinateExterior A from (hB s hs).symm]
    exact congrArg Neg.neg
      (actual_coordinate_exterior_on_slots ((hα s hs).differentiable (by simp) x) ![T x,E i x])
  have hDiv (i : Fin 2) : ContDiffOn ℝ ∞ (fun x => F i x / K x) U :=
    (hF i).fun_div hK hKnonzero
  change ContDiffOn ℝ ∞ (fun x => T x + ((F 1 x / K x) • E 0 x - (F 0 x / K x) • E 1 x)) U
  exact hT.add (((hDiv 1).smul (hE 0)).sub ((hDiv 0).smul (hE 1)))

theorem actual_s3_native_reeb_from_contact_volume_smooth_in_true_stereo
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (hB : ActualS3NativeCovectorHasTrueExterior α B)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0) :
    ActualS3NativeVectorSmoothInTrueCharts (actualS3NativeReebFromContactVolume α B hμ) := by
  intro s hs
  apply contDiff_iff_contDiffAt.2
  intro x
  obtain ⟨j,hj⟩ := actual_s3_native_contact_reeb_true_pivots_cover α B hμ s hs x
  have hO : IsOpen (actualS3ContactPivotOpen α s hs j) :=
    actual_s3_contact_pivot_locus_is_open hα s hs j
  have hLocal := actual_s3_native_contact_reeb_pivot_chart_smooth α B hα hB hμ s hs j
  have hEq : EqOn (actualS3NativeVectorInTrueStereo
      (actualS3NativeReebFromContactVolume α B hμ) s hs)
      (actualS3NativeContactReebPivotChart α B s hs j) (actualS3ContactPivotOpen α s hs j) :=
    fun y hy => actual_s3_native_reeb_from_contact_volume_matches_every_pivot α B hμ s hs j y hy
  exact (hLocal.congr hEq).contDiffAt (hO.mem_nhds hj)

theorem actual_s3_native_reeb_from_contact_volume_inserts_to_same_exterior
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0) :
    actualS3NativeVolumeContraction (actualS3NativeWedgeOneTwo α B)
      (actualS3NativeReebFromContactVolume α B hμ) = B := by
  let R := actualS3NativeReebFromContactVolume α B hμ
  have hR := actual_s3_native_reeb_from_contact_volume_has_original_equations α B hμ
  funext p
  apply ContinuousAlternatingMap.ext
  intro w
  rw [actual_s3_native_contraction_is_true_left_slot,
    actual_s3_native_wedge_left_slots_on_two_kernel α B p (R p) (hR.2 p) w,
    hR.1 p,one_mul]

theorem actual_s3_native_contact_volume_has_unique_smooth_reeb
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (hB : ActualS3NativeCovectorHasTrueExterior α B)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0) :
    ∃! R : ActualS3NativeTangentField,
      ContMDiff I₃ (ModelWithCorners.prod I₃ I₃) ∞ (actualS3NativeBundleSectionOfTangentField R) ∧
      ActualS3NativeReebEquations α B R ∧
      actualS3NativeVolumeContraction (actualS3NativeWedgeOneTwo α B) R = B := by
  let R := actualS3NativeReebFromContactVolume α B hμ
  have hR := actual_s3_native_reeb_from_contact_volume_has_original_equations α B hμ
  exact ⟨R,⟨actual_s3_native_tangent_field_is_smooth_section_of_true_chart_components R
    (actual_s3_native_reeb_from_contact_volume_smooth_in_true_stereo α B hα hB hμ),hR,
    actual_s3_native_reeb_from_contact_volume_inserts_to_same_exterior α B hμ⟩,
    fun _ hU => actual_s3_native_reeb_solution_is_unique_for_same_nonzero_wedge hμ hU.2.1 hR⟩

#print axioms actual_s3_native_contact_reeb_pivot_chart_smooth
#print axioms actual_s3_native_reeb_from_contact_volume_smooth_in_true_stereo
#print axioms actual_s3_native_reeb_from_contact_volume_inserts_to_same_exterior
#print axioms actual_s3_native_contact_volume_has_unique_smooth_reeb

end CannasHarness.Smooth.Ch11ActualS3NativeTangent
