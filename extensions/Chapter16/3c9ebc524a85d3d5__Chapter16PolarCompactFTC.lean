import CannasHarness.Chapter16PolarWirtinger

/-! Actual compact radial FTC and angular periodic cancellation.
Data are real-smooth complex-valued functions, not holomorphic. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch16PolarCompactFTC
open Ch16PolarWirtinger

def radialDerivative (a : ℂ → ℂ) (r t : ℝ) : ℂ :=
  fderiv ℝ a (polarPoint r t) (unitCircle t)

def angularCoefficient (a : ℂ → ℂ) (r t : ℝ) : ℂ :=
  fderiv ℝ a (polarPoint r t) (unitCircle t * Complex.I)

theorem radial_hasDerivAt (a : ℂ → ℂ) (ha : ContDiff ℝ ∞ a) (r t : ℝ) :
    HasDerivAt (fun s : ℝ => a (polarPoint s t)) (radialDerivative a r t) r :=
  (ha.differentiable (by simp) (polarPoint r t)).hasFDerivAt.comp_hasDerivAt r
    (polarPoint_hasDerivAt_radial r t)

theorem angular_hasDerivAt (a : ℂ → ℂ) (ha : ContDiff ℝ ∞ a) (r t : ℝ) :
    HasDerivAt (fun s : ℝ => a (polarPoint r s))
      ((r : ℂ) * angularCoefficient a r t) t := by
  have hh := (ha.differentiable (by simp) (polarPoint r t)).hasFDerivAt.comp_hasDerivAt t
    (polarPoint_hasDerivAt_angular r t)
  have he : (fderiv ℝ a (polarPoint r t)) ((r : ℂ) * (unitCircle t * Complex.I)) =
      (r : ℂ) * angularCoefficient a r t := by
    change (fderiv ℝ a (polarPoint r t)) (r • (unitCircle t * Complex.I)) = _
    rw [map_smul]
    rfl
  rw [he] at hh
  exact hh

theorem angularCoefficient_continuous (a : ℂ → ℂ) (ha : ContDiff ℝ ∞ a) (r : ℝ) :
    Continuous (angularCoefficient a r) := by
  have hf := (contDiff_infty.mp ha 1).continuous_fderiv one_ne_zero
  unfold angularCoefficient polarPoint unitCircle
  exact (hf.comp (continuous_const.mul (continuous_circleMap 0 1))).clm_apply
    ((continuous_circleMap 0 1).mul_const Complex.I)

/-- The genuine angular term integrates to zero by native FTC and
actual periodic endpoints, not an assumed Cauchy formula. -/
theorem integral_angular_zero (a : ℂ → ℂ) (ha : ContDiff ℝ ∞ a)
    {r : ℝ} (hr : r ≠ 0) :
    (∫ t : ℝ in (-Real.pi)..Real.pi, angularCoefficient a r t) = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := -Real.pi) (b := Real.pi)
    (fun t _ => angular_hasDerivAt a ha r t)
    (((angularCoefficient_continuous a ha r).const_mul (r : ℂ)).intervalIntegrable _ _)
  have hp : polarPoint r Real.pi = polarPoint r (-Real.pi) := by
    unfold polarPoint unitCircle
    congr 1
    have hper := (periodic_circleMap 0 1) (-Real.pi)
    rw [show -Real.pi + 2*Real.pi = Real.pi by ring] at hper
    exact hper
  rw [hp,sub_self,intervalIntegral.integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hr)

theorem radialCurve_compact (a : ℂ → ℂ) (hc : HasCompactSupport a) (t : ℝ) :
    HasCompactSupport (fun r : ℝ => a (polarPoint r t)) := by
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall (0 : ℂ)
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (-R) R))
  intro r hr
  apply image_eq_zero_of_notMem_tsupport
  intro hs
  have hb := hR hs
  rw [mem_closedBall,dist_zero_right,polarPoint_norm] at hb
  exact hr ⟨(abs_le.mp hb).1,(abs_le.mp hb).2⟩

/-- The actual radial derivative integrates to minus the central value.
Compact support supplies the infinity boundary; no singular identity is assumed. -/
theorem integral_radial_eq (a : ℂ → ℂ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ ∞ a) (t : ℝ) :
    (∫ r : ℝ in Ioi 0, radialDerivative a r t) = -a 0 := by
  have hd : ContDiff ℝ 1 (fun r : ℝ => a (polarPoint r t)) := by
    apply (contDiff_infty.mp ha 1).comp
    exact Complex.ofRealCLM.contDiff.mul contDiff_const
  have h := (radialCurve_compact a hc t).integral_Ioi_deriv_eq hd 0
  simp only [polarPoint,Complex.ofReal_zero,zero_mul] at h
  convert h using 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  exact (radial_hasDerivAt a ha r t).deriv.symm

#print axioms integral_angular_zero
#print axioms integral_radial_eq
end CannasHarness.Smooth.Ch16PolarCompactFTC
