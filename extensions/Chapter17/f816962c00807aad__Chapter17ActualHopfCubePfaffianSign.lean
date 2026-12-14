import CannasHarness.Chapter17ActualHopfClockFrameKernel
import CannasHarness.Chapter17ActualHopfCubeWedgeAndFaces

/-! Nondegeneracy passes through the actual invertible original cube
derivative in the interior. The true Pfaffian has one strict sign
on the open spatial strip (all clock times); continuity extends
only the weak inequality to its closure. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section
open Set Filter Function
open scoped ContDiff Manifold Topology

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts
local instance : IsManifold hopfRealProductModel ∞ HopfRealProduct := hopfRealProduct_isManifold
local notation "I₀" => 𝓘(ℝ,HopfClockPlane)
local notation "Iₚ" => hopfRealProductModel

def HopfNativeFiberNondegenerate (Ω : HopfProductNativeBilinearField) : Prop :=
  ∀ (p : HopfRealProduct) (u : TangentSpace Iₚ p),
    (∀ v : TangentSpace Iₚ p, Ω p u v = 0) → u = 0

theorem hopfActualCubePulledTwo_nondegenerate_inside (Ω : HopfProductNativeBilinearField)
    (hΩ : HopfNativeFiberNondegenerate Ω) (z : HopfClockPlane)
    (hz : z.2 ∈ HopfSpatialOpenCube) (u : HopfClockPlane)
    (hu : ∀ v, hopfNativeBilinearAlong Ω hopfCompactifiedCubeMap z u v = 0) :
    u = 0 := by
  let p := hopfCompactifiedCubeMap z
  let D : HopfClockPlane →L[ℝ] TangentSpace Iₚ p :=
    mfderiv I₀ Iₚ hopfCompactifiedCubeMap z
  have hD : Bijective D := hopfCompactifiedCubeMap_native_bijective_interior hz
  have h0 : D u=0 := hΩ p (D u) fun v => by
    obtain ⟨w,rfl⟩ := hD.2 v
    exact hu w
  exact hD.1 (h0.trans D.map_zero.symm)

def hopfActualCubeOrderedPfaffian (Ω : HopfProductNativeBilinearField)
    (z : HopfClockPlane) : ℝ :=
  let e := hopfCubeClockBasis
  hopfClockOrderedPfaffian (hopfNativeBilinearAlong Ω hopfCompactifiedCubeMap z)
    (e 0) (e 1) (e 2) (e 3)

theorem hopfActualCubeOrderedPfaffian_ne_zero (Ω : HopfProductNativeBilinearField)
    (hSkew : HopfNativeFiberSkew Ω) (hNondeg : HopfNativeFiberNondegenerate Ω)
    (z : HopfClockPlane) (hz : z.2 ∈ HopfSpatialOpenCube) :
    hopfActualCubeOrderedPfaffian Ω z ≠ 0 :=
  hopfClockSkew_nondegenerate_ordered_pfaffian_ne_zero _ (hopfActualCubePulledTwo_skew Ω hSkew z)
    (hopfActualCubePulledTwo_nondegenerate_inside Ω hNondeg z hz)

theorem hopfActualCubeOrderedPfaffian_continuous (Ω : HopfProductNativeBilinearField)
    (hC : Continuous (hopfNativeBilinearAlong Ω hopfCompactifiedCubeMap)) :
    Continuous (hopfActualCubeOrderedPfaffian Ω) := by
  let C := hopfNativeBilinearAlong Ω hopfCompactifiedCubeMap
  let e := hopfCubeClockBasis
  have h (i j : Fin 4) : Continuous (fun z => C z (e i) (e j)) :=
    (hC.clm_apply continuous_const).clm_apply continuous_const
  exact (((h 0 1).mul (h 2 3)).sub ((h 0 2).mul (h 1 3))).add ((h 0 3).mul (h 1 2))

def HopfSpatialClosedCube : Set X3 :=
  {x | ∀ i, -1 ≤ x i ∧ x i ≤ 1}

theorem hopfClock_radial_open_spatial (z : HopfClockPlane)
    (hz : z.2 ∈ HopfSpatialOpenCube) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    (s • z).2 ∈ HopfSpatialOpenCube := by
  intro i
  change -1 < s*z.2 i ∧ s*z.2 i < 1
  rcases hs.1.eq_or_lt with h0|h0
  · norm_num [← h0]
  · have hl := mul_lt_mul_of_pos_left (hz i).1 h0
    have hu := mul_lt_mul_of_pos_left (hz i).2 h0
    constructor <;> linarith only [hs.2,hl,hu]

theorem hopfClock_radial_closed_enters_open (z : HopfClockPlane)
    (hz : z.2 ∈ HopfSpatialClosedCube) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
    (s • z).2 ∈ HopfSpatialOpenCube := by
  intro i
  change -1 < s*z.2 i ∧ s*z.2 i < 1
  have hl := mul_le_mul_of_nonneg_left (hz i).1 hs.1.le
  have hu := mul_le_mul_of_nonneg_left (hz i).2 hs.1.le
  constructor <;> linarith only [hs.2,hl,hu]

theorem hopfClock_open_spatial_strip_contains_zero :
    (0 : HopfClockPlane).2 ∈ HopfSpatialOpenCube := by
  intro i
  change (-1:ℝ)<0 ∧ (0:ℝ)<1
  norm_num

theorem hopfClock_open_spatial_strip_pathConnected :
    IsPathConnected {z : HopfClockPlane | z.2 ∈ HopfSpatialOpenCube} := by
  refine ⟨0,hopfClock_open_spatial_strip_contains_zero,?_⟩
  intro z hz
  refine JoinedIn.ofLine (f:=fun s : ℝ => s • z) (continuous_id.smul continuous_const).continuousOn
    (zero_smul ℝ z) (one_smul ℝ z) ?_
  rintro w ⟨s,hs,rfl⟩
  exact hopfClock_radial_open_spatial z hz s hs

/-- The explicit path to the origin stays in the open strip. Continuity
forces the sign to be consistent, even for two points at different
clock times. The radial approach to the closed boundary is algebraic;
no positivity at a degenerate boundary frame has been assumed. -/
theorem hopfClock_nonzero_interior_constant_sign
    (f : HopfClockPlane → ℝ) (hf : Continuous f)
    (hn : ∀ z, z.2 ∈ HopfSpatialOpenCube → f z ≠ 0) :
    ∃ ε : ℝ, (ε=1 ∨ ε = -1) ∧
      (∀ z, z.2 ∈ HopfSpatialOpenCube → 0 < ε * f z) ∧
      (∀ z, z.2 ∈ HopfSpatialClosedCube → 0 ≤ ε * f z) := by
  let ε : ℝ := if 0 < f 0 then 1 else -1
  have hε : ε=1 ∨ ε = -1 := by
    by_cases h : 0 < f 0 <;> simp [ε,h]
  have hε0 : ε ≠ 0 := by rcases hε with h|h <;> norm_num [h]
  let g : HopfClockPlane → ℝ := fun z => ε * f z
  have hg : Continuous g := continuous_const.mul hf
  let U := {z : HopfClockPlane | z.2 ∈ HopfSpatialOpenCube}
  have hOrigin : (0 : HopfClockPlane) ∈ U := hopfClock_open_spatial_strip_contains_zero
  have hg0 : 0 < g 0 := by
    by_cases h : 0 < f 0
    · simp [g,ε,h]
    · have h' := lt_of_le_of_ne (le_of_not_gt h) (hn 0 hOrigin)
      simp [g,ε,h,h']
  have hpos (z : HopfClockPlane) (hz : z.2 ∈ HopfSpatialOpenCube) : 0 < g z := by
    by_contra! hbad
    have hU : IsPreconnected U := hopfClock_open_spatial_strip_pathConnected.isConnected.isPreconnected
    obtain ⟨w,hw,hw0⟩ := hU.intermediate_value (show z ∈ U from hz) hOrigin
      hg.continuousOn (show (0:ℝ) ∈ Icc (g z) (g 0) from ⟨hbad,hg0.le⟩)
    exact mul_ne_zero hε0 (hn w hw) hw0
  refine ⟨ε,hε,hpos,?_⟩
  intro z hz
  let F : ℝ → ℝ := fun s => g (s • z)
  have hF : Continuous F := hg.comp (continuous_id.smul continuous_const)
  have hlim' : Tendsto F (𝓝[<] (1:ℝ)) (𝓝 (F 1)) := hF.continuousAt.continuousWithinAt
  have h1 : F 1 = g z := by simp [F]
  have hlim : Tendsto F (𝓝[<] (1:ℝ)) (𝓝 (g z)) := h1 ▸ hlim'
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with s hs
  exact (hpos (s • z) (hopfClock_radial_closed_enters_open z hz s hs)).le

theorem hopfActualCubeOrderedPfaffian_orient (Ω : HopfProductNativeBilinearField)
    (hN : ContDiff ℝ ∞ (hopfClockPullback Ω 1 actualNorthSign))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-1) actualSouthSign))
    (hSkew : HopfNativeFiberSkew Ω) (hNondeg : HopfNativeFiberNondegenerate Ω)
    (hcN : HopfClockSignedClosed (hopfClockPullback Ω 1 actualNorthSign))
    (hcS : HopfClockSignedClosed (hopfClockPullback Ω (-1) actualSouthSign)) :
    ∃ ε : ℝ, (ε=1 ∨ ε = -1) ∧
      (∀ z, z.2 ∈ HopfSpatialOpenCube → 0 < ε * hopfActualCubeOrderedPfaffian Ω z) ∧
      (∀ z, z.2 ∈ HopfSpatialClosedCube → 0 ≤ ε * hopfActualCubeOrderedPfaffian Ω z) := by
  obtain ⟨_,_,_,_,hC,_⟩ := hopfActualCube_literal_closed_twoTensor_pullback_is_exact Ω hN hS hSkew hcN hcS
  exact hopfClock_nonzero_interior_constant_sign _ (hopfActualCubeOrderedPfaffian_continuous Ω hC.continuous)
    (hopfActualCubeOrderedPfaffian_ne_zero Ω hSkew hNondeg)

#print axioms hopfActualCubePulledTwo_nondegenerate_inside
#print axioms hopfActualCubeOrderedPfaffian_ne_zero
#print axioms hopfActualCubeOrderedPfaffian_continuous
#print axioms hopfClock_radial_open_spatial
#print axioms hopfClock_radial_closed_enters_open
#print axioms hopfClock_open_spatial_strip_pathConnected
#print axioms hopfClock_nonzero_interior_constant_sign
#print axioms hopfActualCubeOrderedPfaffian_orient

end CannasHarness.Ch17ActualHopf
