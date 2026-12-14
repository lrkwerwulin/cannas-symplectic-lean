import CannasHarness.Chapter17ActualHopfNativeClockPullback
import CannasHarness.Chapter11ActualS3TrueInversionJet

/-! The polynomially compactified cube in the actual unit S³, using
both original stereographic charts. The true phase-circle product is
smooth and each spatial face collapses to one point of the sphere. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

noncomputable section
open Set Filter Function IsManifold
open scoped Manifold ContDiff Topology

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo
open Smooth.Ch11ActualS3PrimitiveCoordinates
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts
local instance : IsManifold (𝓘(ℝ,X3)) ∞ S3 := actual_standard_s3_is_manifold_two_stereographic
local notation "I₃" => 𝓘(ℝ,X3)
local notation "I₀" => 𝓘(ℝ,HopfClockPlane)
local notation "Iₚ" => hopfRealProductModel

def hopfCubeFactor (i : Fin 3) (x : X3) : ℝ := 1 - (x i)^2

def hopfCubePhi (x : X3) : ℝ :=
  hopfCubeFactor 0 x * hopfCubeFactor 1 x * hopfCubeFactor 2 x

theorem hopfCubeFactor_contDiff (i : Fin 3) : ContDiff ℝ ∞ (hopfCubeFactor i) :=
  contDiff_const.sub ((ContinuousLinearMap.proj i : X3 →L[ℝ] ℝ).contDiff.pow 2)

theorem hopfCubePhi_contDiff : ContDiff ℝ ∞ hopfCubePhi :=
  ((hopfCubeFactor_contDiff 0).mul (hopfCubeFactor_contDiff 1)).mul (hopfCubeFactor_contDiff 2)

@[simp] theorem hopfCubePhi_zero : hopfCubePhi 0 = 1 := by
  norm_num [hopfCubePhi,hopfCubeFactor]

theorem hopfCubePhi_on_boundary (i : Fin 3) (x : X3) (h : (x i)^2 = 1) :
    hopfCubePhi x = 0 := by
  fin_cases i
  · change (x 0)^2 = 1 at h
    simp [hopfCubePhi,hopfCubeFactor,h]
  · change (x 1)^2 = 1 at h
    simp [hopfCubePhi,hopfCubeFactor,h]
  · change (x 2)^2 = 1 at h
    simp [hopfCubePhi,hopfCubeFactor,h]

def hopfCubeNorthCoordinate (x : X3) : X3 := (hopfCubePhi x)⁻¹ • x

def hopfCubeSouthCoordinate (x : X3) : X3 :=
  ((actualHorizontalSq x)⁻¹ * hopfCubePhi x) • x

theorem hopfCubeNorthCoordinate_contDiffAt {x : X3} (h : hopfCubePhi x ≠ 0) :
    ContDiffAt ℝ ∞ hopfCubeNorthCoordinate x :=
  (hopfCubePhi_contDiff.contDiffAt.inv h).smul contDiffAt_id

theorem hopfCubeSouthCoordinate_contDiffAt {x : X3} (h : x ≠ 0) :
    ContDiffAt ℝ ∞ hopfCubeSouthCoordinate x :=
  ((actual_horizontal_sq_smooth.contDiffAt.inv (ne_of_gt (actual_horizontal_sq_pos h))).mul
    hopfCubePhi_contDiff.contDiffAt).smul contDiffAt_id

theorem hopfCubeNorth_inversion_is_south {x : X3} (hφ : hopfCubePhi x ≠ 0) (hx : x ≠ 0) :
    actualInversion (hopfCubeNorthCoordinate x) = hopfCubeSouthCoordinate x := by
  have hq : actualHorizontalSq x ≠ 0 := ne_of_gt (actual_horizontal_sq_pos hx)
  rw [actualInversion,hopfCubeNorthCoordinate,hopfCubeSouthCoordinate,
    actual_horizontal_sq_smul,smul_smul]
  congr 1
  field_simp

/-- No coordinate map is being changed at infinity. This is the
original sphere point obtained from actual stereographic inversion;
the boundary receives the original north pole. -/
def hopfCompactifiedCubeSphere (x : X3) : S3 :=
  if hopfCubePhi x = 0 then actualPole 1 actualNorthSign
  else actualStereoFrom 1 actualNorthSign (hopfCubeNorthCoordinate x)

theorem hopfCompactifiedCubeSphere_north {x : X3} (h : hopfCubePhi x ≠ 0) :
    hopfCompactifiedCubeSphere x = actualStereoFrom 1 actualNorthSign (hopfCubeNorthCoordinate x) :=
  if_neg h

theorem hopfCompactifiedCubeSphere_south {x : X3} (hx : x ≠ 0) :
    hopfCompactifiedCubeSphere x = actualStereoFrom (-1) actualSouthSign (hopfCubeSouthCoordinate x) := by
  by_cases hφ : hopfCubePhi x = 0
  · rw [hopfCompactifiedCubeSphere,if_pos hφ,hopfCubeSouthCoordinate,hφ,mul_zero,zero_smul]
    simpa only [neg_neg] using ((actual_stereo_from_eq_opposite_pole_iff (-1) actualSouthSign
      (by simpa only [neg_neg] using actualNorthSign) (0 : X3)).2 rfl).symm
  · let y := hopfCubeNorthCoordinate x
    have hy : y ≠ 0 := smul_ne_zero (inv_ne_zero hφ) hx
    have he : actualStereoFrom 1 actualNorthSign y ∈ actualSouth.source :=
      (actual_stereo_from_eq_opposite_pole_iff 1 actualNorthSign actualSouthSign y).not.mpr hy
    have hS : actualSouth (actualStereoFrom 1 actualNorthSign y) = hopfCubeSouthCoordinate x :=
      (actual_stereo_opposite_transition 1 actualNorthSign actualSouthSign y hy).trans
        (hopfCubeNorth_inversion_is_south hφ hx)
    calc
      _ = actualStereoFrom 1 actualNorthSign y := hopfCompactifiedCubeSphere_north hφ
      _ = actualStereoFrom (-1) actualSouthSign (actualSouth (actualStereoFrom 1 actualNorthSign y)) :=
        (actualSouth.left_inv he).symm
      _ = _ := congrArg (actualStereoFrom (-1) actualSouthSign) hS

theorem hopfCompactifiedCubeSphere_collapses_face (i : Fin 3) (x : X3) (hi : (x i)^2 = 1) :
    hopfCompactifiedCubeSphere x = actualPole 1 actualNorthSign :=
  if_pos (hopfCubePhi_on_boundary i x hi)

private theorem hopfCube_true_inverse_stereo_smooth (s : ℝ) (hs : s^2=1) :
    ContMDiff I₃ I₃ ∞ (actualStereoFrom s hs) := by
  have he : actualStereo s hs ∈ maximalAtlas I₃ ∞ S3 :=
    IsManifold.subset_maximalAtlas (show actualStereo s hs ∈ atlas X3 S3 from ⟨s,hs,rfl⟩)
  have h := contMDiffOn_extend_symm he
  rw [modelWithCornersSelf_coe,Set.image_id,actual_stereo_target] at h
  exact contMDiffOn_univ.mp h

theorem hopfCompactifiedCubeSphere_contMDiff : ContMDiff I₃ I₃ ∞ hopfCompactifiedCubeSphere := by
  intro x
  by_cases hφ : hopfCubePhi x = 0
  · have hx : x ≠ 0 := by rintro rfl; simp at hφ
    have h :=
      (hopfCube_true_inverse_stereo_smooth (-1) actualSouthSign).contMDiffAt.comp x
        (hopfCubeSouthCoordinate_contDiffAt hx).contMDiffAt
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_compl_singleton.mem_nhds (show x ∈ ({0}ᶜ : Set X3) from hx)]
      with y hy
    exact hopfCompactifiedCubeSphere_south hy
  · have h :=
      (hopfCube_true_inverse_stereo_smooth 1 actualNorthSign).contMDiffAt.comp x
        (hopfCubeNorthCoordinate_contDiffAt hφ).contMDiffAt
    apply h.congr_of_eventuallyEq
    have hopen : IsOpen (hopfCubePhi ⁻¹' ({0}ᶜ : Set ℝ)) :=
      isOpen_compl_singleton.preimage hopfCubePhi_contDiff.continuous
    filter_upwards [hopen.mem_nhds (show x ∈ hopfCubePhi ⁻¹' ({0}ᶜ : Set ℝ) from hφ)]
      with y hy
    exact hopfCompactifiedCubeSphere_north hy

def hopfCompactifiedCubeMap (z : HopfClockPlane) : HopfRealProduct :=
  ((z.1 : HopfUnitCircle),hopfCompactifiedCubeSphere z.2)

theorem hopfCompactifiedCubeMap_north {z : HopfClockPlane} (hφ : hopfCubePhi z.2 ≠ 0) :
    hopfCompactifiedCubeMap z =
      hopfClockSheet 1 actualNorthSign (z.1,hopfCubeNorthCoordinate z.2) :=
  Prod.ext rfl (hopfCompactifiedCubeSphere_north hφ)

theorem hopfCompactifiedCubeMap_south {z : HopfClockPlane} (hx : z.2 ≠ 0) :
    hopfCompactifiedCubeMap z =
      hopfClockSheet (-1) actualSouthSign (z.1,hopfCubeSouthCoordinate z.2) :=
  Prod.ext rfl (hopfCompactifiedCubeSphere_south hx)

theorem hopfCompactifiedCubeMap_north_eventually {z : HopfClockPlane} (hφ : hopfCubePhi z.2 ≠ 0) :
    hopfCompactifiedCubeMap =ᶠ[𝓝 z]
      hopfClockSheet 1 actualNorthSign ∘ Prod.map id hopfCubeNorthCoordinate := by
  have hopen : IsOpen ((hopfCubePhi ∘ Prod.snd : HopfClockPlane → ℝ) ⁻¹' ({0}ᶜ : Set ℝ)) :=
    isOpen_compl_singleton.preimage (hopfCubePhi_contDiff.continuous.comp continuous_snd)
  filter_upwards [hopen.mem_nhds (show z ∈ (hopfCubePhi ∘ Prod.snd : HopfClockPlane → ℝ) ⁻¹'
      ({0}ᶜ : Set ℝ) from hφ)] with y hy
  exact hopfCompactifiedCubeMap_north hy

theorem hopfCompactifiedCubeMap_south_eventually {z : HopfClockPlane} (hx : z.2 ≠ 0) :
    hopfCompactifiedCubeMap =ᶠ[𝓝 z]
      hopfClockSheet (-1) actualSouthSign ∘ Prod.map id hopfCubeSouthCoordinate := by
  have hopen : IsOpen ((Prod.snd : HopfClockPlane → X3) ⁻¹' ({0}ᶜ : Set X3)) :=
    isOpen_compl_singleton.preimage continuous_snd
  filter_upwards [hopen.mem_nhds (show z ∈ (Prod.snd : HopfClockPlane → X3) ⁻¹'
      ({0}ᶜ : Set X3) from hx)] with y hy
  exact hopfCompactifiedCubeMap_south hy

theorem hopfCompactifiedCubeMap_contMDiff : ContMDiff I₀ Iₚ ∞ hopfCompactifiedCubeMap := by
  intro z
  by_cases hφ : hopfCubePhi z.2 = 0
  · have hx : z.2 ≠ 0 := by intro hz; rw [hz,hopfCubePhi_zero] at hφ; norm_num at hφ
    have hinner : ContDiffAt ℝ ∞ (Prod.map id hopfCubeSouthCoordinate : HopfClockPlane → HopfClockPlane) z :=
      contDiffAt_fst.prodMk ((hopfCubeSouthCoordinate_contDiffAt hx).comp z contDiffAt_snd)
    have h := (hopfClockSheet_contMDiff (-1) actualSouthSign).contMDiffAt.comp z hinner.contMDiffAt
    exact h.congr_of_eventuallyEq (hopfCompactifiedCubeMap_south_eventually hx)
  · have hinner : ContDiffAt ℝ ∞ (Prod.map id hopfCubeNorthCoordinate : HopfClockPlane → HopfClockPlane) z :=
      contDiffAt_fst.prodMk ((hopfCubeNorthCoordinate_contDiffAt hφ).comp z contDiffAt_snd)
    have h := (hopfClockSheet_contMDiff 1 actualNorthSign).contMDiffAt.comp z hinner.contMDiffAt
    exact h.congr_of_eventuallyEq (hopfCompactifiedCubeMap_north_eventually hφ)

theorem hopfCompactifiedCubeMap_collapses_spatial_face (t : ℝ) (i : Fin 3) (x : X3) (hi : (x i)^2 = 1) :
    hopfCompactifiedCubeMap (t,x) = ((t:HopfUnitCircle),actualPole 1 actualNorthSign) :=
  Prod.ext rfl (hopfCompactifiedCubeSphere_collapses_face i x hi)

theorem hopfCompactifiedCubeMap_periodOne (z : HopfClockPlane) :
    hopfCompactifiedCubeMap (hopfClockShift z) = hopfCompactifiedCubeMap z := by
  apply Prod.ext
  · exact (hopfUnitCircle_eq_iff (z.1+1) z.1).2 ⟨-1,by norm_num⟩
  · change hopfCompactifiedCubeSphere (z.2+0) = hopfCompactifiedCubeSphere z.2
    rw [add_zero]

#print axioms hopfCubePhi_on_boundary
#print axioms hopfCubeNorth_inversion_is_south
#print axioms hopfCompactifiedCubeSphere_south
#print axioms hopfCompactifiedCubeSphere_collapses_face
#print axioms hopfCompactifiedCubeSphere_contMDiff
#print axioms hopfCompactifiedCubeMap_north_eventually
#print axioms hopfCompactifiedCubeMap_south_eventually
#print axioms hopfCompactifiedCubeMap_contMDiff
#print axioms hopfCompactifiedCubeMap_collapses_spatial_face
#print axioms hopfCompactifiedCubeMap_periodOne

end CannasHarness.Ch17ActualHopf
