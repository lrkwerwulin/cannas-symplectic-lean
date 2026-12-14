import CannasHarness.Chapter11ActualS3NativeContactFrameTransition
import CannasHarness.Chapter11ActualS3ContactKernelGraphHomeomorph

/-! A true local product of the literal contact-plane total subspace of
the already existing unit-sphere tangent bundle. Inherited topology,
underlying tangent chart, and exact forward fiber coordinate are visible. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6900000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11OriginalVolumeContraction
open Bundle Set Function
open scoped Manifold ContDiff

local instance ch11ContactLocalTriv_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11ContactLocalTriv_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

abbrev ActualS3NativeTangentTotal := TangentBundle (𝓘(ℝ, X)) S3

abbrev ActualS3NativeContactTotal (α : NativeCotangentField) :=
  {z : ActualS3NativeTangentTotal // α z.1 z.2 = 0}

def actualS3NativeContactProjectionToBase (α : NativeCotangentField) :
    ActualS3NativeContactTotal α → S3 := fun z => z.1.1

def actualS3NativeContactTotalInclusion (α : NativeCotangentField) :
    ActualS3NativeContactTotal α → ActualS3NativeTangentTotal := fun z => z.1

def actualS3NativeContactTotalOfFiber (α : NativeCotangentField)
    (p : S3) (v : actualS3NativeContactPlane α p) : ActualS3NativeContactTotal α :=
  ⟨⟨p,v.1⟩,v.2⟩

theorem actual_s3_native_contact_total_inclusion_is_embedding (α : NativeCotangentField) :
    Topology.IsEmbedding (actualS3NativeContactTotalInclusion α) :=
  Topology.IsEmbedding.subtypeVal

theorem actual_s3_native_contact_projection_to_base_continuous (α : NativeCotangentField) :
    Continuous (actualS3NativeContactProjectionToBase α) :=
  (FiberBundle.continuous_proj X ActualS3Tangent).comp continuous_subtype_val

def actualS3NativeContactBaseWindow (α : NativeCotangentField) (s : ℝ) (hs : s^2 = 1)
    (j : Fin 3) : Set S3 :=
  (actualStereo s hs).source ∩ (actualStereo s hs) ⁻¹' actualS3ContactPivotOpen α s hs j

theorem actual_s3_native_contact_base_window_is_open {α : NativeCotangentField}
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (s : ℝ) (hs : s^2 = 1) (j : Fin 3) :
    IsOpen (actualS3NativeContactBaseWindow α s hs j) :=
  (actualStereo s hs).continuousOn_toFun.isOpen_inter_preimage (actualStereo s hs).open_source
    (actual_s3_contact_pivot_locus_is_open hα s hs j)

def actualS3NativeContactTotalWindow (α : NativeCotangentField) (s : ℝ) (hs : s^2 = 1)
    (j : Fin 3) : Set (ActualS3NativeContactTotal α) :=
  actualS3NativeContactProjectionToBase α ⁻¹' actualS3NativeContactBaseWindow α s hs j

theorem actual_s3_native_contact_total_window_is_open {α : NativeCotangentField}
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (s : ℝ) (hs : s^2 = 1) (j : Fin 3) :
    IsOpen (actualS3NativeContactTotalWindow α s hs j) :=
  (actual_s3_native_contact_base_window_is_open hα s hs j).preimage
    (actual_s3_native_contact_projection_to_base_continuous α)

theorem actual_s3_preferred_tangent_trivialization_is_actual_stereo
    (s : ℝ) (hs : s^2 = 1) (c p : S3) (hc : chartAt X c = actualStereo s hs)
    (hp : p ∈ (actualStereo s hs).source) (v : ActualS3Tangent p) :
    (trivializationAt X ActualS3Tangent c (⟨p,v⟩ : ActualS3NativeTangentTotal)).2 =
      actualStereoNativeTangentChart s hs p hp v := by
  let e := trivializationAt X ActualS3Tangent c
  have hp' : p ∈ (chartAt X c).source := by rwa [hc]
  have hb : p ∈ e.baseSet := hp'
  rw [e.apply_eq_prod_continuousLinearEquivAt ℝ p hb]
  change e.continuousLinearEquivAt ℝ p hb v = _
  rw [show (e.continuousLinearEquivAt ℝ p hb : ActualS3Tangent p → X) =
    e.continuousLinearMapAt ℝ p from e.coe_continuousLinearEquivAt_eq hb]
  have h := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓘(ℝ, X)) hp'
  rw [actual_s3_ext_chart_is_preferred_chart_map,hc] at h
  change e.continuousLinearMapAt ℝ p = _ at h
  rw [h]
  exact (actual_stereo_native_chart_forward s hs p hp v).symm

theorem actual_s3_native_covector_eval_after_true_chart
    (α : NativeCotangentField) (s : ℝ) (hs : s^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source) (v : ActualS3Tangent p) :
    actualS3NativeCovectorPullback α s hs ((actualStereo s hs) p)
      (actualStereoNativeTangentChart s hs p hp v) = α p v := by
  rw [actual_s3_native_covector_pullback_at_covered_point α s hs p hp]
  change α p ((actualStereoNativeTangentChart s hs p hp).symm
    (actualStereoNativeTangentChart s hs p hp v)) = α p v
  rw [ContinuousLinearEquiv.symm_apply_apply]

def actualS3NativeContactBaseWindowCovector (α : NativeCotangentField)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) :
    actualS3NativeContactBaseWindow α s hs j → Cov :=
  fun p => actualS3NativeCovectorPullback α s hs ((actualStereo s hs) p)

theorem actual_s3_native_contact_base_window_covector_continuous {α : NativeCotangentField}
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (s : ℝ) (hs : s^2 = 1) (j : Fin 3) :
    Continuous (actualS3NativeContactBaseWindowCovector α s hs j) :=
  (hα s hs).continuous.comp ((actualStereo s hs).continuousOn_toFun.comp_continuous
    continuous_subtype_val fun p : actualS3NativeContactBaseWindow α s hs j => p.2.1)

def actualS3NativeContactAmbientWindowHomeomorph (α : NativeCotangentField)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) (c : S3) (hc : chartAt X c = actualStereo s hs) :
    ((π X ActualS3Tangent) ⁻¹' actualS3NativeContactBaseWindow α s hs j) ≃ₜ
      actualS3NativeContactBaseWindow α s hs j × X :=
  (trivializationAt X ActualS3Tangent c).preimageHomeomorph (fun p hp => by
    change p ∈ (chartAt X c).source
    rw [hc]
    exact hp.1)

theorem actual_s3_native_contact_ambient_window_homeomorph_is_true_coordinates
    (α : NativeCotangentField) (s : ℝ) (hs : s^2 = 1) (j : Fin 3)
    (c : S3) (hc : chartAt X c = actualStereo s hs)
    (z : (π X ActualS3Tangent) ⁻¹' actualS3NativeContactBaseWindow α s hs j) :
    actualS3NativeContactAmbientWindowHomeomorph α s hs j c hc z =
      (⟨z.1.1,z.2⟩,actualStereoNativeTangentChart s hs z.1.1 z.2.1 z.1.2) := by
  rw [actualS3NativeContactAmbientWindowHomeomorph, Trivialization.preimageHomeomorph_apply]
  refine Prod.ext rfl ?_
  exact actual_s3_preferred_tangent_trivialization_is_actual_stereo s hs c z.1.1 hc z.2.1 z.1.2

def actualS3NativeContactWindowHomeomorph (α : NativeCotangentField)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) (c : S3) (hc : chartAt X c = actualStereo s hs) :
    actualS3NativeContactTotalWindow α s hs j ≃ₜ
      actualS3NativeContactBaseWindow α s hs j × ActualContactFrameModel := by
  let e := actualS3NativeContactAmbientWindowHomeomorph α s hs j c hc
  let l := actualS3NativeContactBaseWindowCovector α s hs j
  have he (z : (π X ActualS3Tangent) ⁻¹' actualS3NativeContactBaseWindow α s hs j) :
      α z.1.1 z.1.2 = 0 ↔ l (e z).1 (e z).2 = 0 := by
    rw [show e z = _ from actual_s3_native_contact_ambient_window_homeomorph_is_true_coordinates
      α s hs j c hc z]
    change α z.1.1 z.1.2 = 0 ↔ actualS3NativeCovectorPullback α s hs
      ((actualStereo s hs) z.1.1) (actualStereoNativeTangentChart s hs z.1.1 z.2.1 z.1.2) = 0
    rw [actual_s3_native_covector_eval_after_true_chart]
  exact (actual_contact_swap_nested_subtypes (fun z : ActualS3NativeTangentTotal => α z.1 z.2 = 0)
    (fun z => z.1 ∈ actualS3NativeContactBaseWindow α s hs j)).trans
    ((e.subtype he).trans (actualContactKernelGraphHomeomorph l
      (actual_s3_native_contact_base_window_covector_continuous hα s hs j) j
      (fun p => p.2.2)))

theorem actual_s3_native_contact_window_forward_is_true_retained_coordinates
    (α : NativeCotangentField) (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) (c : S3) (hc : chartAt X c = actualStereo s hs)
    (z : actualS3NativeContactTotalWindow α s hs j) :
    actualS3NativeContactWindowHomeomorph α hα s hs j c hc z =
      (⟨z.1.1.1,z.2⟩,fun i =>
        actualStereoNativeTangentChart s hs z.1.1.1 z.2.1 z.1.1.2 (j.succAbove i)) := by
  let w : (π X ActualS3Tangent) ⁻¹' actualS3NativeContactBaseWindow α s hs j := ⟨z.1.1,z.2⟩
  let e := actualS3NativeContactAmbientWindowHomeomorph α s hs j c hc
  change ((e w).1, (fun i : Fin 2 => (e w).2 (j.succAbove i))) = _
  rw [show e w = _ from
    actual_s3_native_contact_ambient_window_homeomorph_is_true_coordinates α s hs j c hc w]

theorem actual_s3_native_contact_local_products_cover
    (α : NativeCotangentField) (R : ActualS3NativeTangentField)
    (hR : ∀ p, α p (R p) = 1) (p : S3) :
    ∃ (s : ℝ) (hs : s^2 = 1) (j : Fin 3),
      chartAt X p = actualStereo s hs ∧ p ∈ actualS3NativeContactBaseWindow α s hs j := by
  obtain ⟨s,hs,hc⟩ := (chart_mem_atlas X p : chartAt X p ∈ atlas X S3)
  obtain ⟨j,hj⟩ := actual_s3_contact_pivots_cover_for_unit_field α R hR s hs ((actualStereo s hs) p)
  exact ⟨s,hs,j,hc, (hc ▸ mem_chart_source X p),hj⟩

#print axioms actual_s3_native_contact_total_inclusion_is_embedding
#print axioms actual_s3_native_contact_total_window_is_open
#print axioms actual_s3_preferred_tangent_trivialization_is_actual_stereo
#print axioms actualS3NativeContactWindowHomeomorph
#print axioms actual_s3_native_contact_window_forward_is_true_retained_coordinates
#print axioms actual_s3_native_contact_local_products_cover
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
