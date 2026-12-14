import CannasHarness.Chapter11ActualS3NativeStereoTangentChain
import CannasHarness.Chapter11ActualS3ClosedTwoChartExactness
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-! A genuine smooth section of the resident native Hom vector bundle
from the tangent of the original unit S³ to its trivial real bundle.
The section is assembled from the compatible primitives of the actual
stereographic atlas; its two literal coordinate exteriors recover the
given closed data. No smooth alternating-two bundle is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates
open Bundle Set Filter Function
open scoped Manifold ContDiff Topology

local instance : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

local notation "I₃" => 𝓘(ℝ, X)

abbrev NativeCotangentFiber (p : S3) :=
  ActualS3Tangent p →L[ℝ] (Bundle.Trivial S3 ℝ) p
abbrev NativeCotangentField := ∀ p : S3, NativeCotangentFiber p
abbrev NativeCotangentTotal := Bundle.TotalSpace Cov NativeCotangentFiber

def actualS3NativeCovectorSection (α : NativeCotangentField) (p : S3) : NativeCotangentTotal :=
  ⟨p, α p⟩

def actualS3NativeCovectorLift (A : X → Cov) (s : ℝ) (hs : s^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source) : NativeCotangentFiber p :=
  (A (actualStereo s hs p)).comp (actualStereoNativeTangentChart s hs p hp).toContinuousLinearMap

theorem actual_s3_native_covector_pair_lifts_agree
    {ΩN ΩS : X → AltTwo}
    (P : ActualSmoothPrimitiveChartPair 1 actualNorthSign actualSouthSign ΩN ΩS)
    (p : S3) (hN : p ∈ actualNorth.source) (hS : p ∈ actualSouth.source) :
    actualS3NativeCovectorLift P.first 1 actualNorthSign p hN =
      actualS3NativeCovectorLift P.second (-1) actualSouthSign p hS := by
  apply ContinuousLinearMap.ext
  intro v
  let tN := actualStereoNativeTangentChart 1 actualNorthSign p hN
  let tS := actualStereoNativeTangentChart (-1) actualSouthSign p hS
  have h := congrArg (fun K : Cov => K (tN v)) (P.same_sphere_overlap p hN hS)
  change P.first (actualNorth p) (tN v) = P.second (actualSouth p)
    (fderiv ℝ (actualStereoSwitch 1 actualNorthSign actualSouthSign : X → X) (actualNorth p) (tN v)) at h
  have he : fderiv ℝ (actualStereoSwitch 1 actualNorthSign actualSouthSign : X → X)
      (actualNorth p) (tN v) = tS v :=
    actual_stereo_transition_intertwines_one_native_tangent 1 actualNorthSign actualSouthSign p hN hS v
  rw [he] at h
  exact h

theorem actual_native_covector_stereo_cover (p : S3) :
    p ∈ actualNorth.source ∨ p ∈ actualSouth.source := by
  change p ∈ actualNorth.source ∪ actualSouth.source
  rw [actual_antipodal_stereo_cover]
  exact mem_univ _

def actualS3NativeCovectorOfPair
    {ΩN ΩS : X → AltTwo}
    (P : ActualSmoothPrimitiveChartPair 1 actualNorthSign actualSouthSign ΩN ΩS) :
    NativeCotangentField := by
  classical
  intro p
  exact if hN : p ∈ actualNorth.source then actualS3NativeCovectorLift P.first 1 actualNorthSign p hN
    else actualS3NativeCovectorLift P.second (-1) actualSouthSign p
      ((actual_native_covector_stereo_cover p).resolve_left hN)

theorem actual_s3_native_covector_pair_matches_north
    {ΩN ΩS : X → AltTwo}
    (P : ActualSmoothPrimitiveChartPair 1 actualNorthSign actualSouthSign ΩN ΩS)
    (p : S3) (hN : p ∈ actualNorth.source) :
    actualS3NativeCovectorOfPair P p = actualS3NativeCovectorLift P.first 1 actualNorthSign p hN := by
  classical
  simp only [actualS3NativeCovectorOfPair,dif_pos hN]

theorem actual_s3_native_covector_pair_matches_south
    {ΩN ΩS : X → AltTwo}
    (P : ActualSmoothPrimitiveChartPair 1 actualNorthSign actualSouthSign ΩN ΩS)
    (p : S3) (hS : p ∈ actualSouth.source) :
    actualS3NativeCovectorOfPair P p = actualS3NativeCovectorLift P.second (-1) actualSouthSign p hS := by
  classical
  by_cases hN : p ∈ actualNorth.source
  · rw [actual_s3_native_covector_pair_matches_north P p hN]
    exact actual_s3_native_covector_pair_lifts_agree P p hN hS
  · simp only [actualS3NativeCovectorOfPair,dif_neg hN]

def actualS3NativeCovectorComponent (α : NativeCotangentField)
    (s : ℝ) (hs : s^2 = 1) (p : S3) (hp : p ∈ (actualStereo s hs).source) : Cov :=
  (α p).comp (actualStereoNativeTangentChart s hs p hp).symm.toContinuousLinearMap

def actualS3NativeCovectorPullback (α : NativeCotangentField)
    (s : ℝ) (hs : s^2 = 1) (x : X) : Cov :=
  let a := actualStereo s hs
  let hx : x ∈ a.target := by simp only [a,actual_stereo_target,mem_univ]
  actualS3NativeCovectorComponent α s hs (a.symm x) (a.symm.map_source hx)

theorem actual_s3_native_covector_pullback_at_covered_point
    (α : NativeCotangentField) (s : ℝ) (hs : s^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source) :
    actualS3NativeCovectorPullback α s hs (actualStereo s hs p) =
      actualS3NativeCovectorComponent α s hs p hp := by
  let a := actualStereo s hs
  let q : a.source := ⟨a.symm (a p),a.symm.map_source (a.map_source hp)⟩
  let r : a.source := ⟨p,hp⟩
  have hqr : q = r := Subtype.ext (a.left_inv hp)
  exact congrArg (fun u : a.source => actualS3NativeCovectorComponent α s hs u.1 u.2) hqr

theorem actual_s3_native_covector_component_recovers_chart
    {α : NativeCotangentField} {A : X → Cov}
    (s : ℝ) (hs : s^2 = 1) (p : S3) (hp : p ∈ (actualStereo s hs).source)
    (h : α p = actualS3NativeCovectorLift A s hs p hp) :
    actualS3NativeCovectorComponent α s hs p hp = A (actualStereo s hs p) := by
  unfold actualS3NativeCovectorComponent
  rw [h]
  apply ContinuousLinearMap.ext
  intro v
  let e := actualStereoNativeTangentChart s hs p hp
  change A (actualStereo s hs p) (e (e.symm v)) = A (actualStereo s hs p) v
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem actual_s3_native_covector_whole_stereo_pullback_recovers
    {α : NativeCotangentField} {A : X → Cov} (s : ℝ) (hs : s^2 = 1)
    (h : ∀ p (hp : p ∈ (actualStereo s hs).source),
      α p = actualS3NativeCovectorLift A s hs p hp) :
    actualS3NativeCovectorPullback α s hs = A := by
  funext x
  let a := actualStereo s hs
  let p := a.symm x
  have hx : x ∈ a.target := by simp only [a,actual_stereo_target,mem_univ]
  have hp : p ∈ a.source := a.symm.map_source hx
  have hax : a p = x := a.right_inv hx
  rw [← hax,actual_s3_native_covector_pullback_at_covered_point α s hs p hp]
  exact actual_s3_native_covector_component_recovers_chart s hs p hp (h p hp)

theorem actual_s3_ext_chart_is_preferred_chart_map (p : S3) :
    (extChartAt I₃ p : S3 → X) = (chartAt X p : S3 → X) := by
  rw [extChartAt_coe,modelWithCornersSelf_coe,id_comp]

theorem actual_s3_ext_chart_inverse_is_preferred_chart_inverse (p : S3) :
    ((extChartAt I₃ p).symm : X → S3) = ((chartAt X p).symm : X → S3) := by
  rw [extChartAt_coe_symm,modelWithCornersSelf_coe_symm,comp_id]

theorem actual_s3_native_hom_coordinates_match_chart
    (α : NativeCotangentField) (s : ℝ) (hs : s^2 = 1) (p y : S3)
    (hc : chartAt X p = actualStereo s hs)
    (hy : y ∈ (actualStereo s hs).source) :
    ContinuousLinearMap.inCoordinates X ActualS3Tangent ℝ (Bundle.Trivial S3 ℝ)
        p y p y (α y) =
      actualS3NativeCovectorComponent α s hs y hy := by
  have hy' : y ∈ (chartAt X p).source := by rwa [hc]
  have hT : (trivializationAt X ActualS3Tangent p).symmL ℝ y =
      (actualStereoNativeTangentChart s hs y hy).symm.toContinuousLinearMap := by
    rw [TangentBundle.symmL_trivializationAt (I := I₃) hy']
    have hu : Set.range I₃ = (univ : Set X) := by simp only [modelWithCornersSelf_coe,range_id]
    rw [hu,mfderivWithin_univ,actual_s3_ext_chart_is_preferred_chart_map,
      actual_s3_ext_chart_inverse_is_preferred_chart_inverse,hc]
    apply ContinuousLinearMap.ext
    intro v
    exact (actual_stereo_native_chart_reverse s hs y hy v).symm
  simp only [ContinuousLinearMap.inCoordinates,Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization,hT,ContinuousLinearMap.id_comp,
    actualS3NativeCovectorComponent]

theorem actual_s3_native_covector_section_smooth_at_preferred_stereo
    {α : NativeCotangentField} {A : X → Cov}
    (s : ℝ) (hs : s^2 = 1) (p : S3) (hc : chartAt X p = actualStereo s hs)
    (hA : ContDiff ℝ ∞ A)
    (h : ∀ y (hy : y ∈ (actualStereo s hs).source),
      α y = actualS3NativeCovectorLift A s hs y hy) :
    ContMDiffAt I₃ (ModelWithCorners.prod I₃ (𝓘(ℝ, Cov))) ∞ (actualS3NativeCovectorSection α) p := by
  refine (contMDiffAt_hom_bundle (F₁ := X) (E₁ := ActualS3Tangent)
    (F₂ := ℝ) (E₂ := Bundle.Trivial S3 ℝ) (IB := I₃) (IM := I₃) (n := ∞)
    (actualS3NativeCovectorSection α)).2 ⟨contMDiffAt_id,?_⟩
  have hd : ContMDiffAt I₃ (𝓘(ℝ, X)) ∞ (actualStereo s hs : S3 → X) p := by
    have hExt : ContMDiffAt I₃ (𝓘(ℝ, X)) ∞ (extChartAt I₃ p) p := contMDiffAt_extChartAt
    rwa [actual_s3_ext_chart_is_preferred_chart_map,hc] at hExt
  have hlocal : ContMDiffAt I₃ (𝓘(ℝ, Cov)) ∞ (fun y => A (actualStereo s hs y)) p :=
    hA.contDiffAt.contMDiffAt.comp p hd
  change ContMDiffAt I₃ (𝓘(ℝ, Cov)) ∞
    (fun y => ContinuousLinearMap.inCoordinates X ActualS3Tangent ℝ (Bundle.Trivial S3 ℝ)
      p y p y (α y)) p
  apply hlocal.congr_of_eventuallyEq
  have hp : p ∈ (actualStereo s hs).source := hc ▸ mem_chart_source X p
  filter_upwards [(actualStereo s hs).open_source.mem_nhds hp] with y hy
  rw [actual_s3_native_hom_coordinates_match_chart α s hs p y hc hy]
  exact actual_s3_native_covector_component_recovers_chart s hs y hy (h y hy)

theorem actual_s3_native_covector_of_pair_is_smooth
    {ΩN ΩS : X → AltTwo}
    (P : ActualSmoothPrimitiveChartPair 1 actualNorthSign actualSouthSign ΩN ΩS) :
    ContMDiff I₃ (ModelWithCorners.prod I₃ (𝓘(ℝ, Cov))) ∞ (actualS3NativeCovectorSection (actualS3NativeCovectorOfPair P)) := by
  classical
  intro p
  by_cases hp : p = actualPole 1 actualNorthSign
  · have hc : chartAt X p = actualStereo (-1) actualSouthSign := by
      change (if p = actualPole 1 actualNorthSign then actualSouth else actualNorth) = _
      rw [if_pos hp]
      rfl
    exact actual_s3_native_covector_section_smooth_at_preferred_stereo (-1) actualSouthSign p hc
      P.second_smooth (actual_s3_native_covector_pair_matches_south P)
  · have hc : chartAt X p = actualStereo 1 actualNorthSign := by
      change (if p = actualPole 1 actualNorthSign then actualSouth else actualNorth) = _
      rw [if_neg hp]
      rfl
    exact actual_s3_native_covector_section_smooth_at_preferred_stereo 1 actualNorthSign p hc
      P.first_smooth (actual_s3_native_covector_pair_matches_north P)

theorem actual_s3_closed_two_chart_data_has_smooth_native_covector
    {ΩN ΩS : X → AltTwo}
    (hΩ : ActualSmoothClosedTwoChartData 1 actualNorthSign actualSouthSign ΩN ΩS) :
    ∃ α : NativeCotangentField, ContMDiff I₃ (ModelWithCorners.prod I₃ (𝓘(ℝ, Cov))) ∞ (actualS3NativeCovectorSection α) ∧
      (∀ x, actualCoordinateExterior (actualS3NativeCovectorPullback α 1 actualNorthSign) x = ΩN x) ∧
      (∀ y, actualCoordinateExterior
        (actualS3NativeCovectorPullback α (-1) actualSouthSign) y = ΩS y) := by
  let P := actual_closed_s3_two_chart_primitive_no_auxiliary_inputs 1 actualNorthSign actualSouthSign hΩ
  let α := actualS3NativeCovectorOfPair P
  have hN : actualS3NativeCovectorPullback α 1 actualNorthSign = P.first :=
    actual_s3_native_covector_whole_stereo_pullback_recovers 1 actualNorthSign
      (actual_s3_native_covector_pair_matches_north P)
  have hS : actualS3NativeCovectorPullback α (-1) actualSouthSign = P.second :=
    actual_s3_native_covector_whole_stereo_pullback_recovers (-1) actualSouthSign
      (actual_s3_native_covector_pair_matches_south P)
  refine ⟨α,actual_s3_native_covector_of_pair_is_smooth P,?_,?_⟩
  · rw [hN]
    exact P.first_exterior
  · rw [hS]
    exact P.second_exterior

#print axioms actual_s3_native_covector_pair_lifts_agree
#print axioms actual_s3_native_covector_pair_matches_north
#print axioms actual_s3_native_covector_pair_matches_south
#print axioms actual_s3_native_covector_pullback_at_covered_point
#print axioms actual_s3_native_covector_component_recovers_chart
#print axioms actual_s3_native_covector_whole_stereo_pullback_recovers
#print axioms actual_s3_native_hom_coordinates_match_chart
#print axioms actual_s3_native_covector_section_smooth_at_preferred_stereo
#print axioms actual_s3_native_covector_of_pair_is_smooth
#print axioms actual_s3_closed_two_chart_data_has_smooth_native_covector
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
