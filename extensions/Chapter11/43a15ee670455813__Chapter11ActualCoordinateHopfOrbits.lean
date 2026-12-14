import CannasHarness.Chapter11ActualHopfMeridianDisk
import CannasHarness.Chapter11OriginalHopfS3ContactPositive
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Actual regular Hopf trajectories on the two coordinate planes
of the original standard S³, and the induced orientation of the
spanning disk's real boundary. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1250000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualHopfMeridian
open Ch11OriginalHopfPositive Ch11ActualS3Stereo
open Set Metric

def actualCoordinateHopfArgument : ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (2*Complex.I)

def actualCoordinateHopfPhase (t : ℝ) : ℂ := Complex.exp (actualCoordinateHopfArgument t)

theorem actual_coordinate_hopf_phase_literal (t : ℝ) :
    actualCoordinateHopfPhase t = Complex.exp (((2*t : ℝ) : ℂ)*Complex.I) := by
  unfold actualCoordinateHopfPhase
  congr 1
  change t • (2*Complex.I) = _
  rw [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem actual_coordinate_hopf_phase_hasDerivAt (t : ℝ) :
    HasDerivAt actualCoordinateHopfPhase (actualCoordinateHopfPhase t * (2*Complex.I)) t := by
  have h : HasDerivAt (actualCoordinateHopfArgument : ℝ → ℂ) (2*Complex.I) t := by
    have h := (actualCoordinateHopfArgument.hasFDerivAt (x:=t)).hasDerivAt
    simpa [actualCoordinateHopfArgument] using h
  exact h.cexp

theorem actual_coordinate_hopf_phase_unit (t : ℝ) : ‖actualCoordinateHopfPhase t‖ = 1 := by
  rw [actual_coordinate_hopf_phase_literal,Complex.norm_exp_ofReal_mul_I]

def actualCoordinateHopfPlane (second : Bool) : ℂ →L[ℝ] Ambient :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (if second then ![0,0,Complex.reCLM,Complex.imCLM]
      else ![Complex.reCLM,Complex.imCLM,0,0]))

theorem actual_coordinate_hopf_plane_norm_sq (second : Bool) (z : ℂ) :
    ‖actualCoordinateHopfPlane second z‖^2 = ‖z‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_four,Complex.sq_norm,Complex.normSq_apply]
  cases second
  · change z.re^2+z.im^2+(0:ℝ)^2+0^2 = z.re*z.re+z.im*z.im
    ring
  · change (0:ℝ)^2+0^2+z.re^2+z.im^2 = z.re*z.re+z.im*z.im
    ring

def actualCoordinateHopfCurve (second : Bool) (t : ℝ) : ActualUnitSphere :=
  ⟨actualCoordinateHopfPlane second (actualCoordinateHopfPhase t), by
    rw [mem_sphere,dist_zero_right]
    have h := actual_coordinate_hopf_plane_norm_sq second (actualCoordinateHopfPhase t)
    rw [actual_coordinate_hopf_phase_unit,one_pow] at h
    nlinarith [norm_nonneg (actualCoordinateHopfPlane second (actualCoordinateHopfPhase t))]⟩

theorem actual_coordinate_hopf_curves_have_true_hopf_speed (second : Bool) (t : ℝ) :
    HasDerivAt (fun y => (actualCoordinateHopfCurve second y).1)
      (originalHopfField (actualCoordinateHopfCurve second t)) t := by
  have h := (actualCoordinateHopfPlane second).hasFDerivAt.comp_hasDerivAt t
    (actual_coordinate_hopf_phase_hasDerivAt t)
  refine h.congr_deriv ?_
  let z := actualCoordinateHopfPhase t
  apply PiLp.ext
  intro i
  cases second
  · fin_cases i
    · change (z*(2*Complex.I)).re = 2*(-z.im)
      norm_num [Complex.mul_re,Complex.mul_im]
      ring
    · change (z*(2*Complex.I)).im = 2*z.re
      norm_num [Complex.mul_re,Complex.mul_im]
      ring
    · change (0:ℝ) = 2*(-0)
      norm_num
    · change (0:ℝ) = 2*0
      norm_num
  · fin_cases i
    · change (0:ℝ) = 2*(-0)
      norm_num
    · change (0:ℝ) = 2*0
      norm_num
    · change (z*(2*Complex.I)).re = 2*(-z.im)
      norm_num [Complex.mul_re,Complex.mul_im]
      ring
    · change (z*(2*Complex.I)).im = 2*z.re
      norm_num [Complex.mul_re,Complex.mul_im]
      ring

theorem actual_coordinate_hopf_curves_are_regular (second : Bool) (t : ℝ) :
    originalHopfField (actualCoordinateHopfCurve second t) ≠ 0 := by
  intro h
  have hs := original_hopf_true_ambient_norm_is_two (actualCoordinateHopfCurve second t)
  rw [h,norm_zero] at hs
  norm_num at hs

theorem actual_coordinate_hopf_curves_have_period_pi (second : Bool) :
    Function.Periodic (actualCoordinateHopfCurve second) Real.pi := by
  intro t
  have h : actualCoordinateHopfPhase (t+Real.pi) = actualCoordinateHopfPhase t := by
    simp only [actual_coordinate_hopf_phase_literal,
      show 2*(t+Real.pi)=2*t+2*Real.pi by ring,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
    exact Complex.exp_mul_I_periodic ((2:ℂ)*(t:ℂ))
  apply Subtype.ext
  exact congrArg (actualCoordinateHopfPlane second) h

theorem actual_coordinate_phase_covers_every_unit (z : ℂ) (hz : ‖z‖=1) :
    ∃ t : ℝ, actualCoordinateHopfPhase t=z := by
  obtain ⟨t,ht⟩ := (Complex.norm_eq_one_iff z).1 hz
  refine ⟨t/2,?_⟩
  rwa [actual_coordinate_hopf_phase_literal,show 2*(t/2)=t by ring]

theorem actual_coordinate_first_hopf_fiber_image :
    range (actualCoordinateHopfCurve false) = {p : ActualUnitSphere | p.1 2=0 ∧ p.1 3=0} := by
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨rfl,rfl⟩
  · intro hp
    let z : ℂ := ⟨p.1 0,p.1 1⟩
    have hR : actualSquaredRadius p.1 = 1 := by
      rw [actual_radius_squared_is_real_euclidean,actual_unit_sphere_norm,one_pow]
    unfold actualSquaredRadius at hR
    rw [Fin.sum_univ_four,hp.1,hp.2] at hR
    have hSq : ‖z‖^2=1 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      change p.1 0*p.1 0+p.1 1*p.1 1=1
      nlinarith only [hR]
    have hz : ‖z‖=1 := (sq_eq_sq₀ (norm_nonneg _) (zero_le_one' ℝ)).1
      (by simpa only [one_pow] using hSq)
    obtain ⟨t,ht⟩ := actual_coordinate_phase_covers_every_unit z hz
    refine ⟨t,Subtype.ext ?_⟩
    change actualCoordinateHopfPlane false (actualCoordinateHopfPhase t)=p.1
    rw [ht]
    apply PiLp.ext
    intro i
    fin_cases i
    · rfl
    · rfl
    · exact hp.1.symm
    · exact hp.2.symm

theorem actual_coordinate_second_hopf_fiber_image :
    range (actualCoordinateHopfCurve true) = {p : ActualUnitSphere | p.1 0=0 ∧ p.1 1=0} := by
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨rfl,rfl⟩
  · intro hp
    let z : ℂ := ⟨p.1 2,p.1 3⟩
    have hR : actualSquaredRadius p.1 = 1 := by
      rw [actual_radius_squared_is_real_euclidean,actual_unit_sphere_norm,one_pow]
    unfold actualSquaredRadius at hR
    rw [Fin.sum_univ_four,hp.1,hp.2] at hR
    have hSq : ‖z‖^2=1 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      change p.1 2*p.1 2+p.1 3*p.1 3=1
      nlinarith only [hR]
    have hz : ‖z‖=1 := (sq_eq_sq₀ (norm_nonneg _) (zero_le_one' ℝ)).1
      (by simpa only [one_pow] using hSq)
    obtain ⟨t,ht⟩ := actual_coordinate_phase_covers_every_unit z hz
    refine ⟨t,Subtype.ext ?_⟩
    change actualCoordinateHopfPlane true (actualCoordinateHopfPhase t)=p.1
    rw [ht]
    apply PiLp.ext
    intro i
    fin_cases i
    · exact hp.1.symm
    · exact hp.2.symm
    · rfl
    · rfl

def actualMeridianBoundaryRead : ℂ →L[ℝ] MeridianPlane :=
  ContinuousLinearMap.pi ![Complex.reCLM,Complex.imCLM]

def actualMeridianRadianBoundary (t : ℝ) : MeridianPlane :=
  actualMeridianBoundaryRead (actualCoordinateHopfPhase t)

theorem actual_meridian_radian_boundary_radius (t : ℝ) :
    actualMeridianSq (actualMeridianRadianBoundary t) = 1 := by
  have h := Complex.sq_norm (actualCoordinateHopfPhase t)
  rw [actual_coordinate_hopf_phase_unit,one_pow,Complex.normSq_apply] at h
  change (actualCoordinateHopfPhase t).re^2 + (actualCoordinateHopfPhase t).im^2 = 1
  nlinarith only [h]

theorem actual_meridian_radian_boundary_has_positive_orientation (t : ℝ) :
    HasDerivAt actualMeridianRadianBoundary
      ![-2*actualMeridianRadianBoundary t 1,2*actualMeridianRadianBoundary t 0] t ∧
    Matrix.det !![actualMeridianRadianBoundary t 0,-2*actualMeridianRadianBoundary t 1;
      actualMeridianRadianBoundary t 1,2*actualMeridianRadianBoundary t 0] = 2 := by
  constructor
  · have h := actualMeridianBoundaryRead.hasFDerivAt.comp_hasDerivAt t
      (actual_coordinate_hopf_phase_hasDerivAt t)
    refine h.congr_deriv ?_
    funext i
    let z := actualCoordinateHopfPhase t
    fin_cases i
    · change (z*(2*Complex.I)).re = -2*z.im
      norm_num [Complex.mul_re,Complex.mul_im]
      ring
    · change (z*(2*Complex.I)).im = 2*z.re
      norm_num [Complex.mul_re,Complex.mul_im]
      ring
  · rw [Matrix.det_fin_two_of]
    have h := actual_meridian_radian_boundary_radius t
    unfold actualMeridianSq at h
    nlinarith only [h]

theorem actual_meridian_radian_boundary_is_same_second_hopf_curve (t : ℝ) :
    actualMeridianSurface (actualMeridianRadianBoundary t) =
      actualCoordinateHopfCurve true t := by
  let u := actualMeridianRadianBoundary t
  have hS : actualMeridianSq u=1 := actual_meridian_radian_boundary_radius t
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i
  · change actualMeridianAmbient u 0 = 0
    rw [actual_meridian_ambient_height,hS]
    norm_num
  · exact actual_meridian_ambient_second_coordinate_zero u
  · change actualMeridianAmbient u 2 = u 0
    rw [(actual_meridian_ambient_transverse_coordinates u).1,hS]
    norm_num
  · change actualMeridianAmbient u 3 = u 1
    rw [(actual_meridian_ambient_transverse_coordinates u).2,hS]
    norm_num

#print axioms actual_coordinate_hopf_curves_have_true_hopf_speed
#print axioms actual_coordinate_hopf_curves_are_regular
#print axioms actual_coordinate_hopf_curves_have_period_pi
#print axioms actual_coordinate_first_hopf_fiber_image
#print axioms actual_coordinate_second_hopf_fiber_image
#print axioms actual_meridian_radian_boundary_has_positive_orientation
#print axioms actual_meridian_radian_boundary_is_same_second_hopf_curve

end CannasHarness.Smooth.Ch11ActualHopfMeridian
