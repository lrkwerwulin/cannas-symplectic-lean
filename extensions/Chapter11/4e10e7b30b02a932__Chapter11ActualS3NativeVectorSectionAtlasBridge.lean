import CannasHarness.Chapter11ActualS3NativeVolumeContraction
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! Smooth real stereographic components give genuine smoothness of
the corresponding section of the actual Mathlib tangent bundle.
The fiber coordinate of the stock tangent trivialization is identified
with the exact previously verified native stereographic tangent map. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates
open Set Filter Function Bundle
open scoped Topology ContDiff Manifold
local notation "I₃" => 𝓘(ℝ, X)

local instance ch11NativeVectorSectionBridge_chartedSpace : ChartedSpace X S3 :=
  actualS3TwoChartedSpace
local instance ch11NativeVectorSectionBridge_isManifold : IsManifold I₃ ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

set_option maxHeartbeats 280000 in
set_option backward.isDefEq.respectTransparency false in
private theorem coveredVectorEvaluation
    (V : ActualS3NativeTangentField) (s : ℝ) (hs : s^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source) :
    actualS3NativeVectorInTrueStereo V s hs (actualStereo s hs p) =
      actualStereoNativeTangentChart s hs p hp (V p) := by
  let a := actualStereo s hs
  let q : a.source := ⟨a.symm (a p),a.symm.map_source (a.map_source hp)⟩
  let r : a.source := ⟨p,hp⟩
  let ev : a.source → X := fun z => actualStereoNativeTangentChart s hs z.1 z.2 (V z.1)
  have h : q = r := Subtype.ext (a.left_inv hp)
  have he : ev q = ev r := congrArg ev h
  change ev q = ev r
  exact he

def actualS3NativeBundleSectionOfTangentField (V : ActualS3NativeTangentField)
    (p : S3) : TangentBundle I₃ S3 :=
  ⟨p,V p⟩

set_option backward.isDefEq.respectTransparency false in
theorem actual_s3_native_vector_true_trivialization_coordinate
    (V : ActualS3NativeTangentField) (s : ℝ) (hs : s^2 = 1)
    (p q : S3) (hc : chartAt X p = actualStereo s hs)
    (hq : q ∈ (actualStereo s hs).source) :
    ((trivializationAt X ActualS3Tangent p) (actualS3NativeBundleSectionOfTangentField V q)).2 =
      actualStereoNativeTangentChart s hs q hq (V q) := by
  have hq' : q ∈ (chartAt X p).source := by rwa [hc]
  have hb : q ∈ (trivializationAt X ActualS3Tangent p).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet (I := I₃)]
  have hL := Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
    (trivializationAt X ActualS3Tangent p) hb (V q)
  have hT : (trivializationAt X ActualS3Tangent p).continuousLinearMapAt ℝ q =
      mfderiv I₃ I₃ (actualStereo s hs : S3 → X) q := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt (I := I₃) hq',
      actual_s3_ext_chart_is_preferred_chart_map,hc]
  change ((trivializationAt X ActualS3Tangent p) ⟨q,V q⟩).2 = _
  calc
    _ = ((trivializationAt X ActualS3Tangent p).continuousLinearMapAt ℝ q) (V q) := hL.symm
    _ = _ := (congrArg (fun A : ActualS3Tangent q →L[ℝ] X => A (V q)) hT).trans
      (actual_stereo_native_chart_forward s hs q hq (V q)).symm

#print axioms actual_s3_native_vector_true_trivialization_coordinate

set_option backward.isDefEq.respectTransparency false in
theorem actual_s3_native_tangent_field_is_smooth_section_of_true_chart_components
    (V : ActualS3NativeTangentField) (hV : ActualS3NativeVectorSmoothInTrueCharts V) :
    ContMDiff I₃ (ModelWithCorners.prod I₃ I₃) ∞ (actualS3NativeBundleSectionOfTangentField V) := by
  intro p
  obtain ⟨s,hs,hc⟩ : ∃ s : ℝ, ∃ hs : s^2 = 1, chartAt X p = actualStereo s hs := by
    classical
    by_cases h : p = actualPole 1 actualNorthSign
    · refine ⟨-1,actualSouthSign,?_⟩
      change (if p = actualPole 1 actualNorthSign then actualSouth else actualNorth) = _
      rw [if_pos h]
      rfl
    · refine ⟨1,actualNorthSign,?_⟩
      change (if p = actualPole 1 actualNorthSign then actualSouth else actualNorth) = _
      rw [if_neg h]
      rfl
  let a := actualStereo s hs
  let Vc := actualS3NativeVectorInTrueStereo V s hs
  have hp : p ∈ a.source := by
    change p ∈ (actualStereo s hs).source
    rw [← hc]
    exact mem_chart_source X p
  have hA : ContMDiffAt I₃ I₃ ∞ (a : S3 → X) p :=
    contMDiffAt_of_mem_maximalAtlas (I := I₃)
      (IsManifold.subset_maximalAtlas (I := I₃) (n := ∞) (show a ∈ atlas X S3 from ⟨s,hs,rfl⟩)) hp
  have hCV : ContMDiffAt I₃ I₃ ∞ (Vc ∘ (a : S3 → X)) p :=
    (hV s hs).contDiffAt.contMDiffAt.comp p hA
  change ContMDiffAt I₃ (ModelWithCorners.prod I₃ I₃) ∞ (fun q => TotalSpace.mk' X q (V q)) p
  apply (Bundle.contMDiffAt_section (F := X) (E := ActualS3Tangent) (IB := I₃)
    (n := ∞) (s := V) p).2
  apply hCV.congr_of_eventuallyEq
  filter_upwards [a.open_source.mem_nhds hp] with q hq
  change ((trivializationAt X ActualS3Tangent p) (actualS3NativeBundleSectionOfTangentField V q)).2 = Vc (a q)
  rw [actual_s3_native_vector_true_trivialization_coordinate V s hs p q hc hq]
  exact (coveredVectorEvaluation V s hs q hq).symm

#print axioms actual_s3_native_tangent_field_is_smooth_section_of_true_chart_components
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
