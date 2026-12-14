import CannasHarness.Chapter11ActualS3StereographicCharts
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.FinCases

/-! The genuine compact oriented-disk carrier for the standard Hopf
fiber example. It is a hemisphere in the exact original Euclidean
S³, realized in the verified south stereographic chart. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualHopfMeridian
open Ch11OriginalHopfPositive Ch11ActualS3Stereo
open Set Metric Topology
open scoped ContDiff Topology

abbrev MeridianPlane := Fin 2 → ℝ

def actualMeridianSq (u : MeridianPlane) : ℝ := u 0 ^ 2 + u 1 ^ 2

def actualMeridianEuclidean : MeridianPlane ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm

def actualMeridianDisc : Set MeridianPlane :=
  actualMeridianEuclidean ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

theorem actual_meridian_euclidean_sq (u : MeridianPlane) :
    ‖actualMeridianEuclidean u‖ ^ 2 = actualMeridianSq u := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  rfl

theorem actual_meridian_mem_disc_iff (u : MeridianPlane) :
    u ∈ actualMeridianDisc ↔ actualMeridianSq u ≤ 1 := by
  change actualMeridianEuclidean u ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ _
  rw [mem_closedBall,dist_zero_right,← actual_meridian_euclidean_sq]
  exact ((sq_le_sq₀ (norm_nonneg _) (zero_le_one' ℝ)).symm.trans (by rw [one_pow]))

theorem actual_meridian_mem_frontier_iff (u : MeridianPlane) :
    u ∈ frontier actualMeridianDisc ↔ actualMeridianSq u = 1 := by
  let e := actualMeridianEuclidean.toHomeomorph
  change u ∈ frontier (e ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ↔ _
  rw [← e.preimage_frontier,frontier_closedBall _ one_ne_zero]
  change actualMeridianEuclidean u ∈ sphere _ _ ↔ _
  rw [mem_sphere,dist_zero_right,← actual_meridian_euclidean_sq]
  exact ((sq_eq_sq₀ (norm_nonneg _) (zero_le_one' ℝ)).symm.trans (by rw [one_pow]))

theorem actual_meridian_disc_compact : IsCompact actualMeridianDisc := by
  let e := actualMeridianEuclidean.toHomeomorph
  change IsCompact (e ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  rw [← e.image_symm]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).image e.symm.continuous

theorem actual_meridian_origin_interior : (0 : MeridianPlane) ∈ interior actualMeridianDisc := by
  let e := actualMeridianEuclidean.toHomeomorph
  change (0 : MeridianPlane) ∈ interior (e ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  rw [← e.preimage_interior,interior_closedBall _ one_ne_zero]
  change actualMeridianEuclidean 0 ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  rw [map_zero]
  exact mem_ball_self zero_lt_one

def actualMeridianInsert : MeridianPlane →L[ℝ] X3 :=
  ContinuousLinearMap.pi ![0,ContinuousLinearMap.proj 0,ContinuousLinearMap.proj 1]

def actualMeridianRead : X3 →L[ℝ] MeridianPlane :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 1,ContinuousLinearMap.proj 2]

theorem actual_meridian_read_left_inverse :
    Function.LeftInverse actualMeridianRead actualMeridianInsert := by
  intro u
  funext i
  fin_cases i <;> rfl

theorem actual_meridian_insert_read_of_zero (x : X3) (hx : x 0 = 0) :
    actualMeridianInsert (actualMeridianRead x) = x := by
  funext i
  fin_cases i
  · exact hx.symm
  · rfl
  · rfl

theorem actual_meridian_insert_sq (u : MeridianPlane) :
    actualHorizontalSq (actualMeridianInsert u) = actualMeridianSq u := by
  unfold actualHorizontalSq
  rw [Fin.sum_univ_three]
  change (0 : ℝ)^2 + (u 0)^2 + (u 1)^2 = _
  simp [actualMeridianSq]

theorem actualMeridianSouthSign : (-1 : ℝ)^2 = 1 := by norm_num

def actualMeridianSurface (u : MeridianPlane) : ActualUnitSphere :=
  actualStereoFrom (-1) actualMeridianSouthSign (actualMeridianInsert u)

def actualMeridianAmbient (u : MeridianPlane) : Ambient := (actualMeridianSurface u).1

theorem actual_meridian_surface_in_true_south_chart (u : MeridianPlane) :
    actualStereo (-1) actualMeridianSouthSign (actualMeridianSurface u) = actualMeridianInsert u :=
  actual_stereo_to_from (-1) actualMeridianSouthSign (actualMeridianInsert u)

theorem actual_meridian_surface_is_embedding : IsEmbedding actualMeridianSurface := by
  let a := actualStereo (-1) actualMeridianSouthSign
  have hA : IsEmbedding a.symm :=
    (a.symm.to_isOpenEmbedding (actual_stereo_target (-1) actualMeridianSouthSign)).isEmbedding
  have hE : IsEmbedding actualMeridianInsert :=
    actual_meridian_read_left_inverse.isEmbedding actualMeridianRead.continuous actualMeridianInsert.continuous
  exact hA.comp hE

theorem actual_meridian_disc_is_embedding :
    IsEmbedding (fun u : actualMeridianDisc => actualMeridianSurface u) :=
  actual_meridian_surface_is_embedding.comp IsEmbedding.subtypeVal

theorem actual_meridian_ambient_smooth : ContDiff ℝ ∞ actualMeridianAmbient :=
  (actual_stereo_from_ambient_smooth (-1)).comp actualMeridianInsert.contDiff

theorem actual_meridian_ambient_height (u : MeridianPlane) :
    actualMeridianAmbient u 0 = (1-actualMeridianSq u)/(1+actualMeridianSq u) := by
  change actualHeight (actualStereoFrom (-1) actualMeridianSouthSign (actualMeridianInsert u)).1 = _
  rw [actual_stereo_from_height,actual_meridian_insert_sq]
  ring

theorem actual_meridian_ambient_second_coordinate_zero (u : MeridianPlane) :
    actualMeridianAmbient u 1 = 0 := by
  change actualHorizontal (actualStereoFrom (-1) actualMeridianSouthSign
    (actualMeridianInsert u)).1 0 = 0
  rw [actual_stereo_from_horizontal]
  change (2/(actualHorizontalSq (actualMeridianInsert u)+1))*0 = 0
  ring

theorem actual_meridian_ambient_transverse_coordinates (u : MeridianPlane) :
    actualMeridianAmbient u 2 = (2/(1+actualMeridianSq u))*u 0 ∧
    actualMeridianAmbient u 3 = (2/(1+actualMeridianSq u))*u 1 := by
  constructor
  · change actualHorizontal (actualStereoFrom (-1) actualMeridianSouthSign
      (actualMeridianInsert u)).1 1 = _
    rw [actual_stereo_from_horizontal,actual_meridian_insert_sq,add_comm (actualMeridianSq u)]
    rfl
  · change actualHorizontal (actualStereoFrom (-1) actualMeridianSouthSign
      (actualMeridianInsert u)).1 2 = _
    rw [actual_stereo_from_horizontal,actual_meridian_insert_sq,add_comm (actualMeridianSq u)]
    rfl

theorem actual_meridian_ambient_derivative_injective (u : MeridianPlane) :
    Function.Injective (fderiv ℝ actualMeridianAmbient u) := by
  let x := actualMeridianAmbient u
  let F := actualMeridianRead ∘ actualStereoAmbient (-1)
  have h := actual_stereo_from_same_denominator (-1) actualMeridianSouthSign
    (actualMeridianInsert u)
  let S : Set Ambient := {p | 1-(-1)*actualHeight p ≠ 0}
  have hx : x ∈ S := by
    change 1-(-1)*actualHeight x ≠ 0
    change (1-(-1)*actualHeight x)=_ at h
    rw [h]
    have hn := actual_horizontal_sq_nonneg (actualMeridianInsert u)
    positivity
  have hcont : Continuous (fun p : Ambient => 1-(-1)*actualHeight p) :=
    continuous_const.sub (continuous_const.mul actualHeight.continuous)
  have hS : IsOpen S := (isOpen_ne : IsOpen {y : ℝ | y ≠ 0}).preimage hcont
  have hC := (actual_stereo_ambient_smooth (-1)).contDiffAt (hS.mem_nhds hx)
  have hF : DifferentiableAt ℝ F x := actualMeridianRead.differentiableAt.comp x
    (hC.differentiableAt (by simp))
  have hD := hF.hasFDerivAt.comp u
    (actual_meridian_ambient_smooth.differentiable (by simp) u).hasFDerivAt
  have hL : F ∘ actualMeridianAmbient = fun y => y := by
    funext y
    change actualMeridianRead (actualStereoAmbient (-1)
      (actualStereoFrom (-1) actualMeridianSouthSign (actualMeridianInsert y)).1) = y
    rw [actual_stereo_to_from (-1) actualMeridianSouthSign]
    exact actual_meridian_read_left_inverse y
  rw [hL] at hD
  have hc := hD.unique (hasFDerivAt_id u)
  intro v w he
  have hv := congrArg (fun D : MeridianPlane →L[ℝ] MeridianPlane => D v) hc
  have hw := congrArg (fun D : MeridianPlane →L[ℝ] MeridianPlane => D w) hc
  change fderiv ℝ F x (fderiv ℝ actualMeridianAmbient u v) = v at hv
  change fderiv ℝ F x (fderiv ℝ actualMeridianAmbient u w) = w at hw
  rw [he] at hv
  exact hv.symm.trans hw

theorem actual_meridian_disc_image_is_original_hemisphere :
    actualMeridianSurface '' actualMeridianDisc =
      {p : ActualUnitSphere | (p.1 1=0) ∧ 0 ≤ p.1 0} := by
  ext p
  constructor
  · rintro ⟨u,hu,rfl⟩
    change actualMeridianAmbient u 1 = 0 ∧ 0 ≤ actualMeridianAmbient u 0
    refine ⟨actual_meridian_ambient_second_coordinate_zero u,?_⟩
    rw [actual_meridian_ambient_height]
    have h := (actual_meridian_mem_disc_iff u).1 hu
    have hs : 0 ≤ actualMeridianSq u := by unfold actualMeridianSq; positivity
    exact div_nonneg (sub_nonneg.mpr h) (by positivity)
  · intro hp
    have h0 : 0 ≤ actualHeight p.1 := hp.2
    have hD : 0 < 1-(-1)*actualHeight p.1 := by linarith only [h0]
    let x := actualStereoAmbient (-1) p.1
    let u := actualMeridianRead x
    have hx : x 0 = 0 := by
      change (1-(-1)*actualHeight p.1)⁻¹ * p.1 1 = 0
      rw [hp.1,mul_zero]
    have hL : actualMeridianInsert u = x := actual_meridian_insert_read_of_zero x hx
    have hq := actual_stereo_to_horizontal_sq (-1) actualMeridianSouthSign p hD.ne'
    have hs : actualHorizontalSq x ≤ 1 := by
      rw [show actualHorizontalSq x =
        (1+(-1)*actualHeight p.1)/(1-(-1)*actualHeight p.1) from hq]
      exact (div_le_one hD).2 (by linarith only [h0])
    refine ⟨u,(actual_meridian_mem_disc_iff u).2 ?_,?_⟩
    · rw [← actual_meridian_insert_sq,hL]
      exact hs
    · unfold actualMeridianSurface
      rw [hL]
      exact actual_stereo_from_to (-1) actualMeridianSouthSign p hD.ne'

theorem actual_meridian_frontier_image_is_second_coordinate_fiber :
    actualMeridianSurface '' frontier actualMeridianDisc =
      {p : ActualUnitSphere | p.1 0=0 ∧ p.1 1=0} := by
  ext p
  constructor
  · rintro ⟨u,hu,rfl⟩
    change actualMeridianAmbient u 0 = 0 ∧ actualMeridianAmbient u 1 = 0
    refine ⟨?_,actual_meridian_ambient_second_coordinate_zero u⟩
    rw [actual_meridian_ambient_height,(actual_meridian_mem_frontier_iff u).1 hu]
    norm_num
  · intro h
    have hP : p ∈ actualMeridianSurface '' actualMeridianDisc := by
      rw [actual_meridian_disc_image_is_original_hemisphere]
      exact ⟨h.2,h.1.ge⟩
    obtain ⟨u,_,rfl⟩ := hP
    have hh : actualMeridianAmbient u 0 = 0 := h.1
    rw [actual_meridian_ambient_height] at hh
    have hs : 0 ≤ actualMeridianSq u := by unfold actualMeridianSq; positivity
    have hn : 1+actualMeridianSq u ≠ 0 := by positivity
    have hE := (div_eq_zero_iff.1 hh).resolve_right hn
    exact ⟨u,(actual_meridian_mem_frontier_iff u).2 (by linarith only [hE]),rfl⟩

#print axioms actual_meridian_disc_compact
#print axioms actual_meridian_origin_interior
#print axioms actual_meridian_disc_is_embedding
#print axioms actual_meridian_surface_in_true_south_chart
#print axioms actual_meridian_ambient_smooth
#print axioms actual_meridian_ambient_derivative_injective
#print axioms actual_meridian_disc_image_is_original_hemisphere
#print axioms actual_meridian_frontier_image_is_second_coordinate_fiber

end CannasHarness.Smooth.Ch11ActualHopfMeridian
