import CannasHarness.Chapter17ActualHopfMixedPeriodStereoCovariance
import CannasHarness.Chapter11ActualPunctureRadialPotentialExists

/-! Compatible interface for the already proved scalar mixed-period
potential. Uses the identical period, same literal sphere and chart
transition, and the exact resident radial Poincaré proof. This avoids
importing the historical degree-one facade into the degree-two
environment. It does not count the potential again or descend the whole
one-form to the global Hopf manifold. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 90000

noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo
open Smooth.Ch11ActualS3PrimitiveCoordinates
open Smooth.Ch11ActualRadialMesh
open Smooth.Ch11ActualS3Slit
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts

private def literalSphereTrace (f : S3 → ℝ) (s : ℝ) (hs : s^2=1) (x : X3) : ℝ :=
  f (actualStereoFrom s hs x)

private def ActualOriginalPeriodTrace (Ω : HopfProductNativeBilinearField) (f : S3 → ℝ) : Prop :=
  ∀ (s : ℝ) (hs : s^2=1),
    ContDiff ℝ ∞ (literalSphereTrace f s hs) ∧
      ∀ x, HasFDerivAt (literalSphereTrace f s hs) (hopfMixedPeriod (hopfClockPullback Ω s hs) x) x

local notation "I₃" => 𝓘(ℝ,X3)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local instance hopfPeriodTrace_sphere_manifold : IsManifold I₃ ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

private theorem clock_trace_whole_euclidean_primitive (Ω : HopfProductNativeBilinearField)
    (s : ℝ) (hs : s^2=1) (hF : ContDiff ℝ ∞ (hopfClockPullback Ω s hs))
    (hC : HopfClockSignedClosed (hopfClockPullback Ω s hs)) :
    ∃ P : X3 → ℝ, ContDiff ℝ ∞ P ∧
      ∀ x, HasFDerivAt P (hopfMixedPeriod (hopfClockPullback Ω s hs) x) x := by
  let B := hopfMixedPeriod (hopfClockPullback Ω s hs)
  have hB : ContDiff ℝ ∞ B := hopfMixedPeriod_contDiff hF
  have hClosed : ∀ x ∈ (univ : Set X3), ∀ u v, fderiv ℝ B x u v = fderiv ℝ B x v u := by
    intro x _ u v
    exact sub_eq_zero.mp (hopfActualMixedPeriod_closed_in_each_stereo Ω s hs hF hC x u v)
  have h := actual_limit_radial_potential_is_smooth_and_primitive
    (U := (univ : Set X3)) isOpen_univ (starConvex_univ (𝕜:=ℝ) (0:X3))
    hB.contDiffOn hClosed
  exact ⟨actualLimitRadialPotential B 0,contDiffOn_univ.1 h.1,fun x => h.2 x (mem_univ x)⟩

private theorem true_stereo_trace_connected_overlap : IsPreconnected ({0}ᶜ : Set X3) := by
  have hn : (1:ℝ) ≠ 0 := one_ne_zero
  have hs : (-1:ℝ) ≠ 0 := by norm_num
  have hN := (actual_slit_starConvex hn).isPathConnected (actual_slit_center_mem hn)
  have hS := (actual_slit_starConvex hs).isPathConnected (actual_slit_center_mem hs)
  have hI : (slitStar 1 ∩ slitStar (-1)).Nonempty := by
    let q : X3 := ![0,1,0]
    have hq : q ∈ transverseAway := Or.inl (show (1:ℝ) ≠ 0 by norm_num)
    exact ⟨q,Or.inr hq,Or.inr hq⟩
  rw [← actual_star_slits_cover_puncture]
  exact (hN.union hS hI).isConnected.isPreconnected

private theorem trace_glue_in_the_original_charts
    (P Q : X3 → ℝ)
    (h : ∀ p : S3, p ∈ actualNorth.source → p ∈ actualSouth.source →
      P (actualNorth p) = Q (actualSouth p)) :
    ∃ f : S3 → ℝ, literalSphereTrace f 1 actualNorthSign = P ∧
      literalSphereTrace f (-1) actualSouthSign = Q := by
  classical
  let f (p : S3) := if p ∈ actualNorth.source then P (actualNorth p) else Q (actualSouth p)
  have hN (p : S3) (hp : p ∈ actualNorth.source) : f p = P (actualNorth p) := if_pos hp
  have hS (p : S3) (hp : p ∈ actualSouth.source) : f p = Q (actualSouth p) := by
    by_cases hn : p ∈ actualNorth.source
    · exact (hN p hn).trans (h p hn hp)
    · exact if_neg hn
  refine ⟨f,?_,?_⟩
  · funext x
    let p := actualNorth.symm x
    have hx : x ∈ actualNorth.target := mem_univ _
    change f p = P x
    rw [hN p (actualNorth.symm.map_source hx),show actualNorth p = x from actualNorth.right_inv hx]
  · funext x
    let p := actualSouth.symm x
    have hx : x ∈ actualSouth.target := mem_univ _
    change f p = Q x
    rw [hS p (actualSouth.symm.map_source hx),show actualSouth p = x from actualSouth.right_inv hx]

private theorem trace_native_smooth
    (Ω : HopfProductNativeBilinearField) (f : S3 → ℝ) (hf : ActualOriginalPeriodTrace Ω f) :
    ContMDiff I₃ Iᵣ ∞ f := by
  intro p
  have hcover : p ∈ actualNorth.source ∨ p ∈ actualSouth.source := by
    change p ∈ actualNorth.source ∪ actualSouth.source
    rw [actual_antipodal_stereo_cover]
    exact mem_univ _
  rcases hcover with hp | hp
  · have ha : actualNorth ∈ IsManifold.maximalAtlas I₃ ∞ S3 :=
      IsManifold.subset_maximalAtlas ⟨1,actualNorthSign,rfl⟩
    have hd : ContMDiffAt I₃ Iᵣ ∞
        (literalSphereTrace f 1 actualNorthSign ∘ (actualNorth : S3 → X3)) p :=
      ((hf 1 actualNorthSign).1.contMDiff.contMDiffAt).comp p
        (contMDiffAt_of_mem_maximalAtlas ha hp)
    apply hd.congr_of_eventuallyEq
    filter_upwards [actualNorth.open_source.mem_nhds hp] with q hq
    change f q = f (actualNorth.symm (actualNorth q))
    rw [actualNorth.left_inv hq]
  · have ha : actualSouth ∈ IsManifold.maximalAtlas I₃ ∞ S3 :=
      IsManifold.subset_maximalAtlas ⟨-1,actualSouthSign,rfl⟩
    have hd : ContMDiffAt I₃ Iᵣ ∞
        (literalSphereTrace f (-1) actualSouthSign ∘ (actualSouth : S3 → X3)) p :=
      ((hf (-1) actualSouthSign).1.contMDiff.contMDiffAt).comp p
        (contMDiffAt_of_mem_maximalAtlas ha hp)
    apply hd.congr_of_eventuallyEq
    filter_upwards [actualSouth.open_source.mem_nhds hp] with q hq
    change f q = f (actualSouth.symm (actualSouth q))
    rw [actualSouth.left_inv hq]

/-- Solve the same mixed-period trace predicate used by the corrected
clock, on precisely the native sphere and the same signed integral.
The historical degree-one facade is not needed here. -/
theorem hopfActualPeriod_has_true_scalar_trace_core (Ω : HopfProductNativeBilinearField)
    (hN : ContDiff ℝ ∞ (hopfClockPullback Ω 1 actualNorthSign))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-1) actualSouthSign))
    (hcN : HopfClockSignedClosed (hopfClockPullback Ω 1 actualNorthSign))
    (hcS : HopfClockSignedClosed (hopfClockPullback Ω (-1) actualSouthSign)) :
    ∃ f : S3 → ℝ, ContMDiff I₃ Iᵣ ∞ f ∧
      ∀ (s : ℝ) (hs : s^2=1), ContDiff ℝ ∞ (fun x => f (actualStereoFrom s hs x)) ∧
        ∀ x, HasFDerivAt (fun y => f (actualStereoFrom s hs y))
          (hopfMixedPeriod (hopfClockPullback Ω s hs) x) x := by
  obtain ⟨P,hPS,hPD⟩ := clock_trace_whole_euclidean_primitive Ω 1 actualNorthSign hN hcN
  obtain ⟨Q,hQS,hQD⟩ := clock_trace_whole_euclidean_primitive Ω (-1) actualSouthSign hS hcS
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
    rw [(hPD x).fderiv,fderiv_comp x (hQD (e x)).differentiableAt (he x hx),(hQD (e x)).fderiv]
    exact hopfActualMixedPeriod_stereo_covariance Ω 1 actualNorthSign actualSouthSign hN hS hx
  obtain ⟨c,hc⟩ := hU.exists_eq_add_of_fderiv_eq true_stereo_trace_connected_overlap
    (hPS.differentiable (by simp)).differentiableOn hCQ hCD
  have hSame (p : S3) (hp : p ∈ actualNorth.source) (hq : p ∈ actualSouth.source) :
      P (actualNorth p) = Q (actualSouth p) + c := by
    let x := actualNorth p
    have hJet : x ∈ e.source := by
      change x ∈ (actualNorth.symm.trans actualSouth).source
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨actualNorth.map_source hp,?_⟩
      change actualNorth.symm x ∈ actualSouth.source
      rwa [show actualNorth.symm x = p from actualNorth.left_inv hp]
    have hx : x ∈ U := by
      rwa [show e.source = U from actual_stereo_transition_source 1 actualNorthSign actualSouthSign] at hJet
    have hy : e x = actualSouth p := by
      change actualSouth (actualNorth.symm x) = actualSouth p
      rw [show actualNorth.symm x = p from actualNorth.left_inv hp]
    have hpq := hc hx
    change P x = Q (e x) + c at hpq
    rwa [hy] at hpq
  obtain ⟨f,hfN,hfS⟩ := trace_glue_in_the_original_charts P (fun x => Q x+c) hSame
  have hf : ActualOriginalPeriodTrace Ω f := by
    intro s hs
    rcases sq_eq_one_iff.mp hs with hm | hm
    · subst s
      rw [show literalSphereTrace f 1 hs = P from hfN]
      exact ⟨hPS,hPD⟩
    · subst s
      rw [show literalSphereTrace f (-1) hs = (fun x => Q x+c) from hfS]
      exact ⟨hQS.add contDiff_const,fun x => (hQD x).add_const c⟩
  exact ⟨f,trace_native_smooth Ω f hf,hf⟩


#print axioms hopfActualPeriod_has_true_scalar_trace_core
end CannasHarness.Ch17ActualHopf
