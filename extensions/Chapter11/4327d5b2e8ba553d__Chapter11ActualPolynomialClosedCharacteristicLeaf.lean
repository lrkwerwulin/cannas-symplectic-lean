import CannasHarness.Chapter11ActualPolynomialCharacteristicDisk
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The full boundary is the image of a nonstationary periodic
trajectory of the true characteristic vector field of the graph.
The derivative comes from the genuine complex exponential, not a
trigonometric derivative restoration or an ambient Reeb flow. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3NativeTangent
open Set Metric
open scoped ContDiff

def twistBoundaryArgument : ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (2 * Complex.I)

def actualTwistBoundaryPhase (t : ℝ) : ℂ := Complex.exp (twistBoundaryArgument t)

def twistBoundaryReadout : ℂ →L[ℝ] ActualSurfaceCoord :=
  ContinuousLinearMap.pi ![Complex.reCLM,Complex.imCLM]

def actualTwistBoundaryCurve (t : ℝ) : ActualSurfaceCoord :=
  twistBoundaryReadout (actualTwistBoundaryPhase t)

theorem actual_twist_boundary_phase_exact (t : ℝ) :
    actualTwistBoundaryPhase t = Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) := by
  unfold actualTwistBoundaryPhase
  congr 1
  change t • (2 * Complex.I) = _
  rw [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem actual_twist_boundary_phase_hasDerivAt (t : ℝ) :
    HasDerivAt actualTwistBoundaryPhase (actualTwistBoundaryPhase t * (2 * Complex.I)) t := by
  have h : HasDerivAt (twistBoundaryArgument : ℝ → ℂ) (2 * Complex.I) t := by
    have h := (twistBoundaryArgument.hasFDerivAt (x := t)).hasDerivAt
    simpa [twistBoundaryArgument] using h
  exact h.cexp

theorem actual_twist_boundary_curve_lies_on_circle (t : ℝ) :
    actualTwistBoundaryCurve t ∈ actualTwistBoundary := by
  have hz : ‖actualTwistBoundaryPhase t‖ = 1 := by
    rw [actual_twist_boundary_phase_exact,Complex.norm_exp_ofReal_mul_I]
  have h := Complex.sq_norm (actualTwistBoundaryPhase t)
  rw [hz,one_pow,Complex.normSq_apply] at h
  change ((actualTwistBoundaryPhase t).re)^2 + ((actualTwistBoundaryPhase t).im)^2 = 1
  simpa only [pow_two] using h.symm

theorem actual_twist_boundary_curve_covers_entire_circle :
    Set.range actualTwistBoundaryCurve = actualTwistBoundary := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    exact actual_twist_boundary_curve_lies_on_circle t
  · intro x hx
    let z : ℂ := ⟨x 0,x 1⟩
    have hz : ‖z‖ = 1 := by
      have hs : ‖z‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        change x 0 * x 0 + x 1 * x 1 = 1
        exact (by simpa only [twistDiskRadiusSq,pow_two] using (show twistDiskRadiusSq x = 1 from hx))
      exact (sq_eq_sq₀ (norm_nonneg _) (zero_le_one' ℝ)).mp (by simpa only [one_pow] using hs)
    obtain ⟨t,ht⟩ := (Complex.norm_eq_one_iff z).1 hz
    refine ⟨t/2,?_⟩
    have hPhase : actualTwistBoundaryPhase (t/2) = z := by
      rwa [actual_twist_boundary_phase_exact,show 2 * (t/2) = t by ring]
    change twistBoundaryReadout (actualTwistBoundaryPhase (t/2)) = x
    rw [hPhase]
    funext i
    fin_cases i <;> rfl

theorem actual_twist_boundary_curve_returns_after_pi :
    Function.Periodic actualTwistBoundaryCurve Real.pi := by
  intro t
  have hP : actualTwistBoundaryPhase (t + Real.pi) = actualTwistBoundaryPhase t := by
    simp only [actual_twist_boundary_phase_exact,show 2 * (t + Real.pi) = 2*t+2*Real.pi by ring,
      Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
    exact Complex.exp_mul_I_periodic ((2 : ℂ) * (t : ℂ))
  exact congrArg twistBoundaryReadout hP

theorem actual_twist_boundary_curve_solves_true_characteristic (t : ℝ) :
    HasDerivAt actualTwistBoundaryCurve (actualTwistDiskCharacteristic (actualTwistBoundaryCurve t)) t := by
  let z := actualTwistBoundaryPhase t
  have h := twistBoundaryReadout.hasFDerivAt.comp_hasDerivAt t (actual_twist_boundary_phase_hasDerivAt t)
  refine h.congr_deriv ?_
  rw [actual_twist_boundary_characteristic_is_real_rotation (actualTwistBoundaryCurve t)
    (actual_twist_boundary_curve_lies_on_circle t)]
  funext i
  fin_cases i
  · change (z * (2 * Complex.I)).re = -2 * z.im
    norm_num [Complex.mul_re,Complex.mul_im]
    ring
  · change (z * (2 * Complex.I)).im = 2 * z.re
    norm_num [Complex.mul_re,Complex.mul_im]
    ring

theorem actual_twist_boundary_curve_speed_nonzero (t : ℝ) :
    actualTwistDiskCharacteristic (actualTwistBoundaryCurve t) ≠ 0 := by
  intro h
  have hz := (actual_twist_disk_characteristic_zero_only_origin _).1 h
  have hr : twistDiskRadiusSq (actualTwistBoundaryCurve t) = 1 := actual_twist_boundary_curve_lies_on_circle t
  rw [hz] at hr
  norm_num [twistDiskRadiusSq] at hr

theorem actual_twist_graph_intersection_is_same_characteristic_line
    (u : ActualSurfaceCoord) (hu : u ≠ 0) :
    let D := (fderiv ℝ actualTwistDiskGraph u).toLinearMap
    Submodule.span ℝ {D (actualTwistDiskCharacteristic u)} =
      D.range ⊓ (actualTwistContactCovector (actualTwistDiskGraph u)).toLinearMap.ker := by
  let D := (fderiv ℝ actualTwistDiskGraph u).toLinearMap
  let W := actualTwistDiskCharacteristic u
  let l := actualTwistDiskCovector u
  have hl : l ≠ 0 := by
    intro hz
    apply hu
    exact (actual_twist_disk_characteristic_zero_only_origin u).1
      ((actual_surface_characteristic_vector_eq_zero_iff l).2 hz)
  have hSpan : Submodule.span ℝ {W} = l.toLinearMap.ker :=
    actual_surface_characteristic_span_is_kernel l hl
  change Submodule.span ℝ {D W} =
    D.range ⊓ (actualTwistContactCovector (actualTwistDiskGraph u)).toLinearMap.ker
  rw [← Set.image_singleton,← Submodule.map_span,hSpan]
  apply Submodule.ext
  intro v
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨⟨w,rfl⟩,hw⟩
  · rintro ⟨⟨w,hw⟩,hv⟩
    refine ⟨w,?_,hw⟩
    change actualTwistContactCovector (actualTwistDiskGraph u) (D w) = 0
    rw [hw]
    exact hv

theorem actual_twist_boundary_graph_curve_regular_and_characteristic (t : ℝ) :
    let u := actualTwistBoundaryCurve t
    let v := fderiv ℝ actualTwistDiskGraph u (actualTwistDiskCharacteristic u)
    HasDerivAt (actualTwistDiskGraph ∘ actualTwistBoundaryCurve) v t ∧
      v ≠ 0 ∧
        Submodule.span ℝ {v} = (fderiv ℝ actualTwistDiskGraph u).toLinearMap.range ⊓
          (actualTwistContactCovector (actualTwistDiskGraph u)).toLinearMap.ker := by
  let u := actualTwistBoundaryCurve t
  have hv := actual_twist_boundary_curve_speed_nonzero t
  have hu : u ≠ 0 := by
    intro hz
    exact hv ((actual_twist_disk_characteristic_zero_only_origin u).2 hz)
  have hD : HasFDerivAt actualTwistDiskGraph (fderiv ℝ actualTwistDiskGraph u) u :=
    (actual_twist_disk_graph_smooth.differentiable (by simp) u).hasFDerivAt
  have hG := hD.comp_hasDerivAt t (actual_twist_boundary_curve_solves_true_characteristic t)
  change HasDerivAt (actualTwistDiskGraph ∘ actualTwistBoundaryCurve)
    (fderiv ℝ actualTwistDiskGraph u (actualTwistDiskCharacteristic u)) t at hG
  exact ⟨hG,
    fun h => hv ((actual_twist_disk_graph_immersed_everywhere u) (h.trans (map_zero _).symm)),
    actual_twist_graph_intersection_is_same_characteristic_line u hu⟩

#print axioms actual_twist_boundary_phase_exact
#print axioms actual_twist_boundary_phase_hasDerivAt
#print axioms actual_twist_boundary_curve_lies_on_circle
#print axioms actual_twist_boundary_curve_covers_entire_circle
#print axioms actual_twist_boundary_curve_returns_after_pi
#print axioms actual_twist_boundary_curve_solves_true_characteristic
#print axioms actual_twist_boundary_curve_speed_nonzero
#print axioms actual_twist_graph_intersection_is_same_characteristic_line
#print axioms actual_twist_boundary_graph_curve_regular_and_characteristic

end CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
