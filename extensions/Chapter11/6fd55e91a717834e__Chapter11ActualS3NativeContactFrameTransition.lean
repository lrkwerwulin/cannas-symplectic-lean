import CannasHarness.Chapter11ActualS3NativeContactPlaneFrames

/-! The real transition coefficients between actual contact-plane
pivot bases. On the original punctured stereographic overlap, transport
the old vector by the true switch derivative and retain the new two
coordinates. These actual entries are smooth on their genuine open
overlap; nothing is asserted outside the two valid pivot patches. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5200000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates
open Set
open scoped Manifold ContDiff

local instance ch11NativeContactFrameTransition_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11NativeContactFrameTransition_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

def actualS3NativeContactFrameTransitionOpen (α : NativeCotangentField)
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1) (j k : Fin 3) : Set X :=
  actualS3ContactPivotOpen α s hs j ∩
    (({0}ᶜ : Set X) ∩ (actualStereoSwitch s hs ht : X → X) ⁻¹' actualS3ContactPivotOpen α (-s) ht k)

def actualS3NativeContactFrameTransitionEntry (α : NativeCotangentField)
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1) (j k : Fin 3) (i l : Fin 2) (x : X) : ℝ :=
  fderiv ℝ (actualStereoSwitch s hs ht : X → X) x
    (actualContactPivotVector (actualS3NativeCovectorPullback α s hs x) j i) (k.succAbove l)

theorem actual_s3_contact_frame_transition_domain_is_open
    {α : NativeCotangentField} (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1) (j k : Fin 3) :
    IsOpen (actualS3NativeContactFrameTransitionOpen α s hs ht j k) := by
  have hF : ContinuousOn (actualStereoSwitch s hs ht : X → X) ({0}ᶜ : Set X) :=
    fun x hx => (actual_stereo_switch_contDiffAt s hs ht hx).continuousAt.continuousWithinAt
  exact (actual_s3_contact_pivot_locus_is_open hα s hs j).inter
    (hF.isOpen_inter_preimage isClosed_singleton.isOpen_compl
      (actual_s3_contact_pivot_locus_is_open hα (-s) ht k))

theorem actual_s3_contact_frame_transition_domain_contains_actual_overlap_point
    (α : NativeCotangentField) (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source) (hq : p ∈ (actualStereo (-s) ht).source)
    (j k : Fin 3)
    (hj : (actualStereo s hs) p ∈ actualS3ContactPivotOpen α s hs j)
    (hk : (actualStereo (-s) ht) p ∈ actualS3ContactPivotOpen α (-s) ht k) :
    (actualStereo s hs) p ∈ actualS3NativeContactFrameTransitionOpen α s hs ht j k := by
  let a := actualStereo s hs
  let b := actualStereo (-s) ht
  let F := actualStereoSwitch s hs ht
  have hx : a p ∈ F.source := by
    change a p ∈ (a.symm.trans b).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨a.map_source hp,?_⟩
    change a.symm (a p) ∈ b.source
    rwa [a.left_inv hp]
  have hx' : a p ∈ ({0}ᶜ : Set X) := by
    rw [← actual_stereo_transition_source s hs ht]
    exact hx
  have hF : F (a p) = b p := congrArg b (a.left_inv hp)
  refine ⟨hj,hx',?_⟩
  change F (a p) ∈ actualS3ContactPivotOpen α (-s) ht k
  rwa [hF]

theorem actual_s3_native_contact_transition_entry_is_true_pivot_change
    (α : NativeCotangentField) (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source) (hq : p ∈ (actualStereo (-s) ht).source)
    (j k : Fin 3)
    (hj : (actualStereo s hs) p ∈ actualS3ContactPivotOpen α s hs j)
    (hk : (actualStereo (-s) ht) p ∈ actualS3ContactPivotOpen α (-s) ht k)
    (i l : Fin 2) :
    (actualContactPivotEquiv (actualS3NativeCovectorPullback α (-s) ht ((actualStereo (-s) ht) p)) k hk).symm
      ((actualS3NativeContactPlaneTrueChartEquiv α (-s) ht p hq)
        (actualS3NativeContactPivotBasis α s hs p hp j hj i)) l =
    actualS3NativeContactFrameTransitionEntry α s hs ht j k i l ((actualStereo s hs) p) := by
  let v : ActualS3Tangent p := actualS3NativeContactPivotBasis α s hs p hp j hj i
  let D := actualStereoNativeTangentChart s hs p hp
  let D' := actualStereoNativeTangentChart (-s) ht p hq
  let F := (actualStereoSwitch s hs ht : X → X)
  let x := (actualStereo s hs) p
  have hOld : D v = actualContactPivotVector (actualS3NativeCovectorPullback α s hs x) j i :=
    actual_s3_native_contact_pivot_basis_has_literal_true_coordinates α s hs p hp j hj i
  change D' v (k.succAbove l) =
    fderiv ℝ F x (actualContactPivotVector (actualS3NativeCovectorPullback α s hs x) j i) (k.succAbove l)
  rw [← hOld]
  exact (congrArg (fun z : X => z (k.succAbove l))
    (actual_stereo_transition_intertwines_one_native_tangent s hs ht p hp hq v)).symm

theorem actual_s3_native_contact_frame_transition_entries_smooth
    {α : NativeCotangentField} (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1) (j k : Fin 3) (i l : Fin 2) :
    ContDiffOn ℝ ∞ (actualS3NativeContactFrameTransitionEntry α s hs ht j k i l)
      (actualS3NativeContactFrameTransitionOpen α s hs ht j k) := by
  let F := (actualStereoSwitch s hs ht : X → X)
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ F) ({0}ᶜ : Set X) := by
    intro x hx
    exact ((actual_stereo_switch_contDiffAt s hs ht hx).fderiv_right (by simp)).contDiffWithinAt
  let U := actualS3NativeContactFrameTransitionOpen α s hs ht j k
  have hf : ContDiffOn ℝ ∞ (fderiv ℝ F) U := hD.mono (fun _ hx => hx.2.1)
  have hv : ContDiffOn ℝ ∞ (fun x => actualContactPivotVector (actualS3NativeCovectorPullback α s hs x) j i) U :=
    (actual_s3_contact_pivot_coordinate_field_smooth hα s hs j i).mono (fun _ hx => hx.1)
  let L : X →L[ℝ] ℝ := ContinuousLinearMap.proj (k.succAbove l)
  exact L.contDiff.comp_contDiffOn (hf.clm_apply hv)

#print axioms actual_s3_contact_frame_transition_domain_is_open
#print axioms actual_s3_contact_frame_transition_domain_contains_actual_overlap_point
#print axioms actual_s3_native_contact_transition_entry_is_true_pivot_change
#print axioms actual_s3_native_contact_frame_transition_entries_smooth
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
