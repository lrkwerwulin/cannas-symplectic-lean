import CannasHarness.Chapter17ActualHopfNativeClosedMixedPeriod
import CannasHarness.Chapter11ActualS3NativeScalarDSquared
import CannasHarness.Chapter11ActualPunctureRadialPotentialExists

/-! A genuine smooth real scalar potential for the actual native
closed mixed period on S³. The whole-chart radial primitives differ
by a constant on the connected punctured overlap, and the same
native scalar differential recovers the original cotangent section. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 90000

noncomputable section
open Set Filter Function
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates
open Ch11ActualRadialMesh Ch11ActualS3Slit

local instance : ChartedSpace X3 S3 := actualS3TwoChartedSpace
local instance : IsManifold (𝓘(ℝ,X3)) ∞ S3 := actual_standard_s3_is_manifold_two_stereographic
local notation "I₃" => 𝓘(ℝ,X3)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

theorem actualS3NativeClosedOne_whole_stereo_potential (B : ActualS3SmoothNativeOneForm)
    (hB : actualS3NativeExteriorOne B = 0) (s : ℝ) (hs : s^2=1) :
    ∃ P : X3 → ℝ, ContDiff ℝ ∞ P ∧
      ∀ x, HasFDerivAt P (actualS3NativeCovectorPullback B.1 s hs x) x := by
  let A := actualS3NativeCovectorPullback B.1 s hs
  have hsmooth : ContDiff ℝ ∞ A :=
    actual_s3_native_covector_has_smooth_actual_chart_pullback B.2 s hs
  have hsymm : ∀ x ∈ (univ : Set X3), ∀ v w,
      fderiv ℝ A x v w = fderiv ℝ A x w v := by
    intro x _ v w
    have hh := congrArg (fun f : X3 → AltTwo => f x ![v,w])
      (actual_s3_native_exterior_one_in_any_true_stereo_chart B s hs).symm
    rw [hB] at hh
    have hz : actualCoordinateExterior A x ![v,w] = (0 : ℝ) := hh
    rw [actual_coordinate_exterior_on_slots (hsmooth.differentiable (by simp) x)] at hz
    exact sub_eq_zero.mp hz
  have h := actual_limit_radial_potential_is_smooth_and_primitive
    (U := (univ : Set X3)) isOpen_univ (starConvex_univ (𝕜:=ℝ) (0:X3))
      hsmooth.contDiffOn hsymm
  exact ⟨actualLimitRadialPotential A 0,contDiffOn_univ.1 h.1,fun x => h.2 x (mem_univ x)⟩

theorem actualS3StereoPuncture_isPreconnected : IsPreconnected ({0}ᶜ : Set X3) := by
  have hn : (1:ℝ) ≠ 0 := one_ne_zero
  have hs : (-1:ℝ) ≠ 0 := by norm_num
  have hN := (actual_slit_starConvex hn).isPathConnected (actual_slit_center_mem hn)
  have hS := (actual_slit_starConvex hs).isPathConnected (actual_slit_center_mem hs)
  let x : X3 := ![0,1,0]
  have hX : x ∈ transverseAway := Or.inl (show (1:ℝ) ≠ 0 by norm_num)
  have hI : (slitStar 1 ∩ slitStar (-1)).Nonempty := ⟨x,Or.inr hX,Or.inr hX⟩
  rw [← actual_star_slits_cover_puncture]
  exact (hN.union hS hI).isConnected.isPreconnected

structure ActualS3ScalarPotentialPair (β : NativeCotangentField) where
  north : X3 → ℝ
  south : X3 → ℝ
  north_smooth : ContDiff ℝ ∞ north
  south_smooth : ContDiff ℝ ∞ south
  north_primitive : ∀ x, HasFDerivAt north (actualS3NativeCovectorPullback β 1 actualNorthSign x) x
  south_primitive : ∀ x, HasFDerivAt south (actualS3NativeCovectorPullback β (-1) actualSouthSign x) x
  at_true_overlap : ∀ p : S3, p ∈ actualNorth.source → p ∈ actualSouth.source →
    north (actualNorth p) = south (actualSouth p)

theorem actualS3NativeClosedOne_has_compatible_scalar_pair (B : ActualS3SmoothNativeOneForm)
    (hB : actualS3NativeExteriorOne B = 0) : Nonempty (ActualS3ScalarPotentialPair B.1) := by
  obtain ⟨P,hPS,hPD⟩ := actualS3NativeClosedOne_whole_stereo_potential B hB 1 actualNorthSign
  obtain ⟨Q,hQS,hQD⟩ := actualS3NativeClosedOne_whole_stereo_potential B hB (-1) actualSouthSign
  let e := actualStereoSwitch 1 actualNorthSign actualSouthSign
  let U : Set X3 := {0}ᶜ
  have hU : IsOpen U := isOpen_compl_singleton
  have he : ∀ x ∈ U, DifferentiableAt ℝ (e : X3 → X3) x :=
    fun _ hx => (actual_stereo_switch_true_fderiv 1 actualNorthSign actualSouthSign hx).differentiableAt
  have hCQ : DifferentiableOn ℝ (Q ∘ (e : X3 → X3)) U := by
    intro x hx
    exact ((hQD (e x)).differentiableAt.comp x (he x hx)).differentiableWithinAt
  have hCD : Set.EqOn (fderiv ℝ P) (fderiv ℝ (Q ∘ (e : X3 → X3))) U := by
    intro x hx
    rw [(hPD x).fderiv, fderiv_comp x (hQD (e x)).differentiableAt (he x hx), (hQD (e x)).fderiv]
    exact actual_s3_native_covector_pullbacks_agree_on_true_puncture B.1
      1 actualNorthSign actualSouthSign hx
  obtain ⟨c,hc⟩ := hU.exists_eq_add_of_fderiv_eq actualS3StereoPuncture_isPreconnected
    (hPS.differentiable (by simp)).differentiableOn hCQ hCD
  refine ⟨{
    north := P
    south := fun x => Q x + c
    north_smooth := hPS
    south_smooth := hQS.add contDiff_const
    north_primitive := hPD
    south_primitive := fun x => (hQD x).add_const c
    at_true_overlap := ?_
    }⟩
  intro p hp hq
  let x := actualNorth p
  have hJet : x ∈ e.source := by
    change x ∈ (actualNorth.symm.trans actualSouth).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨actualNorth.map_source hp,?_⟩
    change actualNorth.symm x ∈ actualSouth.source
    rw [show actualNorth.symm x = p from actualNorth.left_inv hp]
    exact hq
  have hx : x ∈ U := by
    rwa [show e.source = U from actual_stereo_transition_source 1 actualNorthSign actualSouthSign] at hJet
  have hEq : e x = actualSouth p := by
    change actualSouth (actualNorth.symm x) = actualSouth p
    rw [show actualNorth.symm x = p from actualNorth.left_inv hp]
  have h := hc hx
  change P x = Q (e x) + c at h
  rw [hEq] at h
  exact h

def actualS3NativeScalarOfPotentialPair {β : NativeCotangentField}
    (P : ActualS3ScalarPotentialPair β) (p : S3) : ℝ := by
  classical
  exact if p ∈ actualNorth.source then P.north (actualNorth p) else P.south (actualSouth p)

theorem actualS3NativeScalarOfPotentialPair_on_north {β : NativeCotangentField}
    (P : ActualS3ScalarPotentialPair β) (p : S3) (hp : p ∈ actualNorth.source) :
    actualS3NativeScalarOfPotentialPair P p = P.north (actualNorth p) := by
  unfold actualS3NativeScalarOfPotentialPair
  exact if_pos hp

theorem actualS3NativeScalarOfPotentialPair_on_south {β : NativeCotangentField}
    (P : ActualS3ScalarPotentialPair β) (p : S3) (hp : p ∈ actualSouth.source) :
    actualS3NativeScalarOfPotentialPair P p = P.south (actualSouth p) := by
  by_cases hN : p ∈ actualNorth.source
  · rw [actualS3NativeScalarOfPotentialPair_on_north P p hN]
    exact P.at_true_overlap p hN hp
  · unfold actualS3NativeScalarOfPotentialPair
    exact if_neg hN

theorem actualS3NativeScalarOfPotentialPair_in_literal_charts {β : NativeCotangentField}
    (P : ActualS3ScalarPotentialPair β) :
    actualS3NativeScalarOfPotentialPair P ∘ (actualNorth.symm : X3 → S3) = P.north ∧
    actualS3NativeScalarOfPotentialPair P ∘ (actualSouth.symm : X3 → S3) = P.south := by
  constructor
  · funext x
    have h : x ∈ actualNorth.target := mem_univ x
    change actualS3NativeScalarOfPotentialPair P (actualNorth.symm x) = P.north x
    rw [actualS3NativeScalarOfPotentialPair_on_north P _ (actualNorth.symm.map_source h),
      actualNorth.right_inv h]
  · funext x
    have h : x ∈ actualSouth.target := mem_univ x
    change actualS3NativeScalarOfPotentialPair P (actualSouth.symm x) = P.south x
    rw [actualS3NativeScalarOfPotentialPair_on_south P _ (actualSouth.symm.map_source h),
      actualSouth.right_inv h]

theorem actualS3NativeScalarOfPotentialPair_contMDiff {β : NativeCotangentField}
    (P : ActualS3ScalarPotentialPair β) :
    ContMDiff I₃ Iᵣ ∞ (actualS3NativeScalarOfPotentialPair P) := by
  intro p
  rcases actual_native_covector_stereo_cover p with hp|hp
  · have hN : actualNorth ∈ IsManifold.maximalAtlas I₃ ∞ S3 :=
      IsManifold.subset_maximalAtlas ⟨1,actualNorthSign,rfl⟩
    have hd : ContMDiffAt I₃ Iᵣ ∞ (P.north ∘ (actualNorth : S3 → X3)) p :=
      (P.north_smooth.contMDiff.contMDiffAt).comp p (contMDiffAt_of_mem_maximalAtlas hN hp)
    apply hd.congr_of_eventuallyEq
    filter_upwards [actualNorth.open_source.mem_nhds hp] with q hq
    exact actualS3NativeScalarOfPotentialPair_on_north P q hq
  · have hS : actualSouth ∈ IsManifold.maximalAtlas I₃ ∞ S3 :=
      IsManifold.subset_maximalAtlas ⟨-1,actualSouthSign,rfl⟩
    have hd : ContMDiffAt I₃ Iᵣ ∞ (P.south ∘ (actualSouth : S3 → X3)) p :=
      (P.south_smooth.contMDiff.contMDiffAt).comp p (contMDiffAt_of_mem_maximalAtlas hS hp)
    apply hd.congr_of_eventuallyEq
    filter_upwards [actualSouth.open_source.mem_nhds hp] with q hq
    exact actualS3NativeScalarOfPotentialPair_on_south P q hq

theorem actualS3NativeScalarOfPotentialPair_true_differential {β : NativeCotangentField}
    (P : ActualS3ScalarPotentialPair β) :
    actualS3NativeRealDifferential (actualS3NativeScalarOfPotentialPair P) = β := by
  let g := actualS3NativeScalarOfPotentialPair P
  let A := actualS3NativeRealDifferential g
  have hg : ContMDiff I₃ Iᵣ ∞ g := actualS3NativeScalarOfPotentialPair_contMDiff P
  have ⟨hN,hS⟩ := actualS3NativeScalarOfPotentialPair_in_literal_charts P
  have hCN : actualS3NativeCovectorPullback A 1 actualNorthSign =
                  actualS3NativeCovectorPullback β 1 actualNorthSign := by
    rw [actual_s3_native_real_differential_in_true_stereo hg 1 actualNorthSign]
    change fderiv ℝ (g ∘ (actualNorth.symm : X3 → S3)) = _
    rw [show g ∘ (actualNorth.symm : X3 → S3) = P.north from hN]
    exact funext fun x => (P.north_primitive x).fderiv
  have hCS : actualS3NativeCovectorPullback A (-1) actualSouthSign =
                  actualS3NativeCovectorPullback β (-1) actualSouthSign := by
    rw [actual_s3_native_real_differential_in_true_stereo hg (-1) actualSouthSign]
    change fderiv ℝ (g ∘ (actualSouth.symm : X3 → S3)) = _
    rw [show g ∘ (actualSouth.symm : X3 → S3) = P.south from hS]
    exact funext fun x => (P.south_primitive x).fderiv
  funext p
  rcases actual_native_covector_stereo_cover p with hp|hp
  · calc
      A p = actualS3NativeCovectorLift (actualS3NativeCovectorPullback A 1 actualNorthSign)
        1 actualNorthSign p hp :=
          actual_s3_native_covector_value_recovers_from_own_stereo_pullback A 1 actualNorthSign p hp
      _ = β p := by
        rw [hCN]
        exact (actual_s3_native_covector_value_recovers_from_own_stereo_pullback
          β 1 actualNorthSign p hp).symm
  · calc
      A p = actualS3NativeCovectorLift (actualS3NativeCovectorPullback A (-1) actualSouthSign)
        (-1) actualSouthSign p hp :=
          actual_s3_native_covector_value_recovers_from_own_stereo_pullback A (-1) actualSouthSign p hp
      _ = β p := by
        rw [hCS]
        exact (actual_s3_native_covector_value_recovers_from_own_stereo_pullback
          β (-1) actualSouthSign p hp).symm

theorem actualS3NativeClosedOne_has_smooth_scalar_potential (B : ActualS3SmoothNativeOneForm)
    (hB : actualS3NativeExteriorOne B = 0) :
    ∃ f : S3 → ℝ, ContMDiff I₃ Iᵣ ∞ f ∧ actualS3NativeRealDifferential f = B.1 := by
  obtain ⟨P⟩ := actualS3NativeClosedOne_has_compatible_scalar_pair B hB
  exact ⟨actualS3NativeScalarOfPotentialPair P,actualS3NativeScalarOfPotentialPair_contMDiff P,
    actualS3NativeScalarOfPotentialPair_true_differential P⟩

#print axioms actualS3NativeClosedOne_whole_stereo_potential
#print axioms actualS3StereoPuncture_isPreconnected
#print axioms actualS3NativeClosedOne_has_compatible_scalar_pair
#print axioms actualS3NativeScalarOfPotentialPair_in_literal_charts
#print axioms actualS3NativeScalarOfPotentialPair_contMDiff
#print axioms actualS3NativeScalarOfPotentialPair_true_differential
#print axioms actualS3NativeClosedOne_has_smooth_scalar_potential
end CannasHarness.Smooth.Ch11ActualS3NativeTangent

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo Smooth.Ch11ActualS3NativeTangent
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts

theorem hopfActualMixedPeriodNativeOneForm_has_scalar_potential
    (Ω : HopfProductNativeBilinearField) (H : HopfClockClosedActualData Ω) :
    ∃ f : S3 → ℝ, ContMDiff (𝓘(ℝ,X3)) (𝓘(ℝ,ℝ)) ∞ f ∧
      actualS3NativeRealDifferential f = (hopfActualMixedPeriodNativeOneForm Ω H).1 := by
  exact actualS3NativeClosedOne_has_smooth_scalar_potential (hopfActualMixedPeriodNativeOneForm Ω H)
    (hopfActualMixedPeriodNativeOneForm_d_eq_zero Ω H)

#print axioms hopfActualMixedPeriodNativeOneForm_has_scalar_potential
end CannasHarness.Ch17ActualHopf

