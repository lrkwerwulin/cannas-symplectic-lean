import CannasHarness.Chapter17ActualHopfMixedPeriodStereoCovariance
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! The true clock sheet of the actual smooth Hopf product has an
invertible differential, with inverse from a matching atlas chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000

noncomputable section
open Set Filter Function IsManifold
open scoped Manifold ContDiff Topology

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo
open Smooth.Ch11ActualS3PrimitiveCoordinates
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts
local instance : IsManifold hopfRealProductModel ∞ HopfRealProduct := hopfRealProduct_isManifold
local notation "I₀" => 𝓘(ℝ,HopfClockPlane)
local notation "Iₚ" => hopfRealProductModel

/-- The true extended atlas chart; its numerical readout is the
original chart because the product model map is the identity. -/
def hopfClockChartReadout (a s : ℝ) (hs : s^2=1) : HopfRealProduct → HopfClockPlane :=
  (hopfRealProductChart a s hs).extend Iₚ

theorem hopfClockChartReadout_apply (a s : ℝ) (hs : s^2=1) (q : HopfRealProduct) :
    hopfClockChartReadout a s hs q = hopfRealProductChart a s hs q := rfl

theorem hopfClockChartReadout_contMDiffAt (a s : ℝ) (hs : s^2=1)
    {q : HopfRealProduct} (hq : q ∈ (hopfRealProductChart a s hs).source) :
    ContMDiffAt Iₚ I₀ ∞ (hopfClockChartReadout a s hs) q :=
  contMDiffAt_extend (IsManifold.subset_maximalAtlas (hopfRealProductChart_mem_atlas a s hs)) hq

def hopfClockTangent (s : ℝ) (hs : s^2=1) (z : HopfClockPlane) :
    HopfClockPlane →L[ℝ] HopfClockPlane :=
  mfderiv I₀ Iₚ (hopfClockSheet s hs) z

def hopfClockReadoutTangent (a s : ℝ) (hs : s^2=1) (q : HopfRealProduct) :
    HopfClockPlane →L[ℝ] HopfClockPlane :=
  mfderiv Iₚ I₀ (hopfClockChartReadout a s hs) q

theorem hopfClockReadout_left_inverse_deriv (a s : ℝ) (hs : s^2=1)
    {z : HopfClockPlane} (hz : z ∈ (hopfRealProductChart a s hs).target) :
    (hopfClockReadoutTangent a s hs (hopfClockSheet s hs z)).comp (hopfClockTangent s hs z) =
      ContinuousLinearMap.id ℝ HopfClockPlane := by
  let e := hopfRealProductChart a s hs
  let R := hopfClockChartReadout a s hs
  let S := hopfClockSheet s hs
  have hq : S z ∈ e.source := e.map_target hz
  have hR : MDifferentiableAt Iₚ I₀ R (S z) :=
    (hopfClockChartReadout_contMDiffAt a s hs hq).mdifferentiableAt (by simp)
  have hS : MDifferentiableAt I₀ Iₚ S z :=
    (hopfClockSheet_contMDiff s hs).contMDiffAt.mdifferentiableAt (by simp)
  have h := mfderiv_comp z hR hS
  have he : R ∘ S =ᶠ[𝓝 z] id :=
    Filter.mem_of_superset (e.open_target.mem_nhds hz) (fun _ hw => e.right_inv hw)
  rw [he.mfderiv_eq (I:=I₀) (I':=I₀), mfderiv_id] at h
  exact h.symm

theorem hopfClockReadout_right_inverse_deriv (a s : ℝ) (hs : s^2=1)
    {z : HopfClockPlane} (hz : z ∈ (hopfRealProductChart a s hs).target) :
    (hopfClockTangent s hs z).comp (hopfClockReadoutTangent a s hs (hopfClockSheet s hs z)) =
      ContinuousLinearMap.id ℝ HopfClockPlane := by
  let e := hopfRealProductChart a s hs
  let R := hopfClockChartReadout a s hs
  let S := hopfClockSheet s hs
  let q := S z
  have hq : q ∈ e.source := e.map_target hz
  have hR : MDifferentiableAt Iₚ I₀ R q :=
    (hopfClockChartReadout_contMDiffAt a s hs hq).mdifferentiableAt (by simp)
  have hS : MDifferentiableAt I₀ Iₚ S (R q) :=
    (hopfClockSheet_contMDiff s hs).contMDiffAt.mdifferentiableAt (by simp)
  have h := mfderiv_comp q hS hR
  have he : S ∘ R =ᶠ[𝓝 q] id :=
    Filter.mem_of_superset (e.open_source.mem_nhds hq) (fun _ hw => e.left_inv hw)
  rw [he.mfderiv_eq (I:=Iₚ) (I':=Iₚ), mfderiv_id] at h
  change ContinuousLinearMap.id ℝ HopfClockPlane =
    (hopfClockTangent s hs (R q)).comp (hopfClockReadoutTangent a s hs q) at h
  have hr : R q = z := e.right_inv hz
  rwa [hr,eq_comm] at h

def hopfClockNativeTangentEquiv (s : ℝ) (hs : s^2=1) (z : HopfClockPlane) :
    HopfClockPlane ≃L[ℝ] TangentSpace Iₚ (hopfClockSheet s hs z) := by
  change HopfClockPlane ≃L[ℝ] HopfClockPlane
  let D := hopfClockTangent s hs z
  let C := hopfClockReadoutTangent z.1 s hs (hopfClockSheet s hs z)
  have hz := hopfClockSheet_mem_matching_target s hs z
  exact
    { D with
      invFun := C
      continuous_toFun := D.cont
      continuous_invFun := C.cont
      left_inv := fun v => congrArg (fun L : HopfClockPlane →L[ℝ] HopfClockPlane => L v)
        (hopfClockReadout_left_inverse_deriv z.1 s hs hz)
      right_inv := fun v => congrArg (fun L : HopfClockPlane →L[ℝ] HopfClockPlane => L v)
        (hopfClockReadout_right_inverse_deriv z.1 s hs hz) }

theorem hopfClockNativeTangentEquiv_apply (s : ℝ) (hs : s^2=1)
    (z v : HopfClockPlane) :
    hopfClockNativeTangentEquiv s hs z v = mfderiv I₀ Iₚ (hopfClockSheet s hs) z v := rfl

theorem hopfClockTangent_surjective (s : ℝ) (hs : s^2=1) (z : HopfClockPlane) :
    Surjective (hopfClockTangent s hs z) :=
  (hopfClockNativeTangentEquiv s hs z).surjective

theorem hopfClockTangent_int_shift (s : ℝ) (hs : s^2=1) (t : ℝ) (x : X3) (k : ℤ) :
    hopfClockTangent s hs (t+k,x) = hopfClockTangent s hs (t,x) := by
  have h : Periodic (fun u : ℝ => hopfClockTangent s hs (u,x)) 1 := by
    intro u
    have he : (u+1,x) = hopfClockShift (u,x) := by simp [hopfClockShift]
    change hopfClockTangent s hs (u+1,x) = hopfClockTangent s hs (u,x)
    rw [he]
    exact hopfClockSheet_mfderiv_periodOne s hs (u,x)
  simpa only [mul_one] using h.int_mul k t

theorem hopfClockSheet_represents_every_product_point (q : HopfRealProduct) :
    ∃ (s : ℝ) (hs : s^2=1) (z : HopfClockPlane), hopfClockSheet s hs z = q := by
  have hc : IsOpenQuotientMap (fun r : ℝ => (r : HopfUnitCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  obtain ⟨t,ht⟩ := hc.surjective q.1
  have hcover : q.2 ∈ actualNorth.source ∪ actualSouth.source := by
    rw [actual_antipodal_stereo_cover]; trivial
  rcases hcover with hN|hS
  · exact ⟨1,actualNorthSign,(t,actualNorth q.2),Prod.ext ht (actualNorth.left_inv hN)⟩
  · exact ⟨-1,actualSouthSign,(t,actualSouth q.2),Prod.ext ht (actualSouth.left_inv hS)⟩

theorem hopfClockSheet_same_stereo_coordinates (s : ℝ) (hs : s^2=1) {z w : HopfClockPlane}
    (h : hopfClockSheet s hs z = hopfClockSheet s hs w) :
    ∃ k : ℤ, w = (z.1+(k:ℝ),z.2) := by
  obtain ⟨k,hk⟩ := (hopfUnitCircle_eq_iff z.1 w.1).mp (congrArg Prod.fst h)
  have hsp := congrArg (fun q : HopfRealProduct => actualStereo s hs q.2) h
  change actualStereo s hs ((actualStereo s hs).symm z.2) =
    actualStereo s hs ((actualStereo s hs).symm w.2) at hsp
  have hz : z.2 ∈ (actualStereo s hs).target := by rw [actual_stereo_target]; trivial
  have hw : w.2 ∈ (actualStereo s hs).target := by rw [actual_stereo_target]; trivial
  rw [(actualStereo s hs).right_inv hz,(actualStereo s hs).right_inv hw] at hsp
  exact ⟨k,Prod.ext hk.symm hsp.symm⟩

theorem hopfClockSheet_opposite_stereo_coordinates (s : ℝ) (hs : s^2=1) (ht : (-s)^2=1)
    {z w : HopfClockPlane} (h : hopfClockSheet s hs z = hopfClockSheet (-s) ht w) :
    z.2 ≠ 0 ∧ ∃ k : ℤ, w = (z.1+(k:ℝ),actualStereoSwitch s hs ht z.2) := by
  obtain ⟨k,hk⟩ := (hopfUnitCircle_eq_iff z.1 w.1).mp (congrArg Prod.fst h)
  have hsp : actualStereoFrom s hs z.2 = actualStereoFrom (-s) ht w.2 := congrArg Prod.snd h
  have hw : w.2 ∈ (actualStereo (-s) ht).target := by rw [actual_stereo_target]; trivial
  have hq : actualStereoFrom (-s) ht w.2 ∈ (actualStereo (-s) ht).source :=
    (actualStereo (-s) ht).map_target hw
  rw [← hsp,actual_stereo_source] at hq
  refine ⟨(actual_stereo_from_eq_opposite_pole_iff s hs ht z.2).not.mp hq, k, Prod.ext hk.symm ?_⟩
  change w.2 = actualStereo (-s) ht (actualStereoFrom s hs z.2)
  rw [hsp]
  exact ((actualStereo (-s) ht).right_inv hw).symm

#print axioms hopfClockChartReadout_apply
#print axioms hopfClockReadout_left_inverse_deriv
#print axioms hopfClockReadout_right_inverse_deriv
#print axioms hopfClockNativeTangentEquiv
#print axioms hopfClockNativeTangentEquiv_apply
#print axioms hopfClockTangent_surjective
#print axioms hopfClockTangent_int_shift
#print axioms hopfClockSheet_represents_every_product_point
#print axioms hopfClockSheet_same_stereo_coordinates
#print axioms hopfClockSheet_opposite_stereo_coordinates

end CannasHarness.Ch17ActualHopf
