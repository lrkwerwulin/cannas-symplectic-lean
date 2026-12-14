import CannasHarness.Chapter11ActualS3NativeOneTwoWedge

/-! Cannas p.66 b002–b005 for the same native α, V and γ. The
positive normalization is actually V/(α(V)). Given the genuine
primitive equation on the two original charts, the smooth contact
volume and both actual Reeb contractions are proved. No positivity
or primitive equation for an unrelated covector is inferred. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3RadialTwo
open scoped Manifold ContDiff

local instance ch11NativeNormalizedContactField_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11NativeNormalizedContactField_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

def actualS3NativeNormalizedPositiveField
    (α : NativeCotangentField) (V : ActualS3NativeTangentField) : ActualS3NativeTangentField :=
  fun p => ((α p (V p))⁻¹ : ℝ) • V p

abbrev ActualS3NativeCovectorSmoothInTrueCharts (α : NativeCotangentField) :=
  ∀ (s : ℝ) (hs : s^2 = 1), ContDiff ℝ ∞ (actualS3NativeCovectorPullback α s hs)

def ActualS3NativeCovectorHasTrueExterior (α : NativeCotangentField)
    (B : ActualNativeAlternatingField 2) : Prop :=
  ∀ (s : ℝ) (hs : s^2 = 1),
    actualCoordinateExterior (actualS3NativeCovectorPullback α s hs) = actualNativeAltStereoPullback B s hs

theorem actual_s3_native_normalized_field_has_true_chart
    (α : NativeCotangentField) (V : ActualS3NativeTangentField)
    (s : ℝ) (hs : s^2 = 1) (x : X) :
    actualS3NativeVectorInTrueStereo (actualS3NativeNormalizedPositiveField α V) s hs x =
      ((actualS3NativeCovectorPullback α s hs x (actualS3NativeVectorInTrueStereo V s hs x))⁻¹ : ℝ) •
        actualS3NativeVectorInTrueStereo V s hs x := by
  let a := actualStereo s hs
  have hx : x ∈ a.target := by simp only [a,actual_stereo_target,Set.mem_univ]
  let p := a.symm x
  let D := actualStereoNativeTangentChart s hs p (a.symm.map_source hx)
  change D (((α p (V p))⁻¹ : ℝ) • V p) = ((α p (D.symm (D (V p))))⁻¹ : ℝ) • D (V p)
  rw [ContinuousLinearEquiv.symm_apply_apply,map_smul]

theorem actual_s3_native_normalized_field_smooth_in_true_charts
    {α : NativeCotangentField} {V : ActualS3NativeTangentField}
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hV : ActualS3NativeVectorSmoothInTrueCharts V)
    (hpos : ∀ p, 0 < α p (V p)) :
    ActualS3NativeVectorSmoothInTrueCharts (actualS3NativeNormalizedPositiveField α V) := by
  intro s hs
  let c : X → ℝ := fun x => actualS3NativeCovectorPullback α s hs x (actualS3NativeVectorInTrueStereo V s hs x)
  have hc : ContDiff ℝ ∞ c := (hα s hs).clm_apply (hV s hs)
  have hn : ∀ x, c x ≠ 0 := by
    intro x
    change actualS3NativeCovectorPullback α s hs x (actualS3NativeVectorInTrueStereo V s hs x) ≠ 0
    rw [actual_s3_native_speed_is_true_chart_evaluation]
    exact ne_of_gt (hpos ((actualStereo s hs).symm x))
  have he : actualS3NativeVectorInTrueStereo (actualS3NativeNormalizedPositiveField α V) s hs =
      fun x => (c x)⁻¹ • actualS3NativeVectorInTrueStereo V s hs x :=
    funext fun x => actual_s3_native_normalized_field_has_true_chart α V s hs x
  rw [he]
  exact (hc.inv hn).smul (hV s hs)

theorem actual_s3_native_positive_normalized_unit_evaluation
    (α : NativeCotangentField) (V : ActualS3NativeTangentField) (p : S3)
    (h : 0 < α p (V p)) :
    α p (actualS3NativeNormalizedPositiveField α V p) = 1 := by
  simp only [actualS3NativeNormalizedPositiveField,map_smul,smul_eq_mul,inv_mul_cancel₀ (ne_of_gt h)]

theorem actual_s3_native_normalized_annihilates_true_contraction
    (α : NativeCotangentField) (γ : ActualNativeAlternatingField 3) (V : ActualS3NativeTangentField)
    (p : S3) (u : ActualS3Tangent p) :
    actualS3NativeVolumeContraction γ V p ![actualS3NativeNormalizedPositiveField α V p,u] = 0 := by
  let B := actualS3NativeVolumeContraction γ V p
  have h0 : B ![V p,u] = 0 := by
    change actualS3NativeVolumeContraction γ V p ![V p,u] = 0
    rw [actual_s3_native_contraction_is_true_left_slot]
    exact (γ p).map_eq_zero_of_eq _ (show
      Matrix.vecCons (V p) ![V p,u] (0 : Fin 3) = Matrix.vecCons (V p) ![V p,u] (1 : Fin 3) from rfl)
      Fin.zero_ne_one
  let c : ℝ := (α p (V p))⁻¹
  change B (Matrix.vecCons (c • V p) ![u]) = 0
  rw [ContinuousAlternatingMap.vecCons_smul]
  change c • B ![V p,u] = 0
  rw [h0,smul_zero]

theorem actual_s3_native_wedge_true_contraction_volume_nonzero
    (α : NativeCotangentField) (γ : ActualNativeAlternatingField 3) (V : ActualS3NativeTangentField)
    (hγ : ∀ p, γ p ≠ 0) (hpos : ∀ p, 0 < α p (V p)) :
    ∀ p, actualS3NativeWedgeOneTwo α (actualS3NativeVolumeContraction γ V) p ≠ 0 := by
  rw [actual_s3_native_wedge_true_contraction_is_speed_times_volume]
  intro p he
  apply hγ p
  have h := congrArg (fun B : ActualNativeAlternating 3 p => ((α p (V p))⁻¹ : ℝ) • B) he
  simpa only [smul_smul,inv_mul_cancel₀ (ne_of_gt (hpos p)),one_smul,smul_zero] using h

theorem actual_s3_native_normalized_inserts_contact_volume_to_same_two_form
    (α : NativeCotangentField) (γ : ActualNativeAlternatingField 3) (V : ActualS3NativeTangentField)
    (hpos : ∀ p, 0 < α p (V p)) :
    actualS3NativeVolumeContraction (actualS3NativeWedgeOneTwo α (actualS3NativeVolumeContraction γ V))
      (actualS3NativeNormalizedPositiveField α V) = actualS3NativeVolumeContraction γ V := by
  rw [actual_s3_native_wedge_true_contraction_is_speed_times_volume]
  funext p
  apply ContinuousAlternatingMap.ext
  intro u
  simp only [actual_s3_native_contraction_is_true_left_slot,ContinuousAlternatingMap.smul_apply,
    actualS3NativeNormalizedPositiveField,ContinuousAlternatingMap.vecCons_smul,smul_smul,
    mul_inv_cancel₀ (ne_of_gt (hpos p)),one_smul]

theorem actual_s3_native_contact_wedge_smooth_in_true_charts
    {α : NativeCotangentField} {γ : ActualNativeAlternatingField 3} {V : ActualS3NativeTangentField}
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hγ : ActualS3NativeVolumeSmoothInTrueCharts γ)
    (hV : ActualS3NativeVectorSmoothInTrueCharts V) :
    ActualS3NativeVolumeSmoothInTrueCharts
      (actualS3NativeWedgeOneTwo α (actualS3NativeVolumeContraction γ V)) := by
  intro s hs
  have he : actualNativeAltStereoPullback
      (actualS3NativeWedgeOneTwo α (actualS3NativeVolumeContraction γ V)) s hs =
      fun x => (actualS3NativeCovectorPullback α s hs x (actualS3NativeVectorInTrueStereo V s hs x)) •
        actualNativeAltStereoPullback γ s hs x :=
    funext fun x => actual_s3_native_wedge_true_contraction_weighted_chart α γ V s hs x
  rw [he]
  exact ((hα s hs).clm_apply (hV s hs)).smul (hγ s hs)

theorem actual_s3_native_exterior_contraction_zero_of_true_primitive
    {α : NativeCotangentField} {γ : ActualNativeAlternatingField 3} {V : ActualS3NativeTangentField}
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hγ : ActualS3NativeVolumeSmoothInTrueCharts γ)
    (hV : ActualS3NativeVectorSmoothInTrueCharts V)
    (hEq : ActualS3NativeCovectorHasTrueExterior α (actualS3NativeVolumeContraction γ V)) :
    actualS3NativeExteriorTwo (actualS3NativeSmoothVolumeContraction γ V hγ hV) = 0 := by
  apply (actual_s3_native_exterior_two_vanishes_iff_actual_chart_closure _).2
  intro s hs x
  change actualCoordinateExteriorTwo
    (actualNativeAltStereoPullback (actualS3NativeVolumeContraction γ V) s hs) x = 0
  rw [← hEq s hs]
  exact actual_coordinate_exterior_one_is_closed (hα s hs) x

theorem actual_s3_native_positive_primitive_gives_same_normalized_reeb_and_contact_volume
    (α : NativeCotangentField) (γ : ActualNativeAlternatingField 3) (V : ActualS3NativeTangentField)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hγ : ActualS3NativeVolumeSmoothInTrueCharts γ)
    (hV : ActualS3NativeVectorSmoothInTrueCharts V)
    (hEq : ActualS3NativeCovectorHasTrueExterior α (actualS3NativeVolumeContraction γ V))
    (hVolume : ∀ p, γ p ≠ 0) (hPos : ∀ p, 0 < α p (V p)) :
    let R := actualS3NativeNormalizedPositiveField α V
    let dα := actualS3NativeVolumeContraction γ V
    let μ := actualS3NativeWedgeOneTwo α dα
    ActualS3NativeVectorSmoothInTrueCharts R ∧
      (∀ p, α p (R p) = 1) ∧ (∀ p u, dα p ![R p,u] = 0) ∧
      ActualS3NativeVolumeSmoothInTrueCharts μ ∧ (∀ p, μ p ≠ 0) ∧
      actualS3NativeVolumeContraction μ R = dα ∧
      actualS3NativeExteriorTwo (actualS3NativeSmoothVolumeContraction γ V hγ hV) = 0 :=
  ⟨actual_s3_native_normalized_field_smooth_in_true_charts hα hV hPos,
    fun p => actual_s3_native_positive_normalized_unit_evaluation α V p (hPos p),
    actual_s3_native_normalized_annihilates_true_contraction α γ V,
    actual_s3_native_contact_wedge_smooth_in_true_charts hα hγ hV,
    actual_s3_native_wedge_true_contraction_volume_nonzero α γ V hVolume hPos,
    actual_s3_native_normalized_inserts_contact_volume_to_same_two_form α γ V hPos,
    actual_s3_native_exterior_contraction_zero_of_true_primitive hα hγ hV hEq⟩

#print axioms actual_s3_native_normalized_field_has_true_chart
#print axioms actual_s3_native_normalized_field_smooth_in_true_charts
#print axioms actual_s3_native_positive_normalized_unit_evaluation
#print axioms actual_s3_native_normalized_annihilates_true_contraction
#print axioms actual_s3_native_wedge_true_contraction_volume_nonzero
#print axioms actual_s3_native_normalized_inserts_contact_volume_to_same_two_form
#print axioms actual_s3_native_contact_wedge_smooth_in_true_charts
#print axioms actual_s3_native_exterior_contraction_zero_of_true_primitive
#print axioms actual_s3_native_positive_primitive_gives_same_normalized_reeb_and_contact_volume
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
