import CannasHarness.Chapter28SurfaceRadialAverage
import CannasHarness.Chapter29IntervalGlobalSymplectic

/-! General local radial symplectic straightening in real dimension two.
The density need NOT be radial; rotation invariance is only needed for
circle equivariance. The true integral, its square root and derivative
supply the chart map, rather than an assumed Moser solution.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Chapter28SurfaceRadialStraightening
open NativeDHSmoothParameterIntegral
open CannasHarness.Chapter28SurfaceRadialAverage
open CannasHarness.Chapter29IntervalLocalSymplectic
open CannasHarness.Chapter29IntervalGlobalSymplectic

def radialFactor (f : ℂ → ℝ) (z : ℂ) : ℝ := Real.sqrt (radialAverage f z)
def straighten (f : ℂ → ℝ) (z : ℂ) : ℂ := (radialFactor f z : ℂ)*z

@[simp] theorem straighten_zero (f : ℂ → ℝ) : straighten f 0 = 0 := by simp [straighten]

@[simp] theorem radialFactor_zero (f : ℂ → ℝ) : radialFactor f 0 = Real.sqrt (f 0) := by
  rw [radialFactor,radialAverage_zero]

theorem radialFactor_pos (f : ℂ → ℝ) (r m : ℝ) (hf : ContDiffOn ℝ ∞ f (ball 0 r))
    (hm : 0 < m) (hbound : ∀ w ∈ ball 0 r, m ≤ f w) {z : ℂ} (hz : z ∈ ball 0 r) :
    0 < radialFactor f z :=
  Real.sqrt_pos.mpr (hm.trans_le (radialAverage_lower_bound f r m hf hbound hz))

theorem radialFactor_contDiffOn (f : ℂ → ℝ) (r m : ℝ) (hf : ContDiffOn ℝ ∞ f (ball 0 r))
    (hm : 0 < m) (hbound : ∀ w ∈ ball 0 r, m ≤ f w) :
    ContDiffOn ℝ ∞ (radialFactor f) (ball 0 r) :=
  (radialAverage_contDiffOn f r hf).sqrt (fun _ hz ↦
    (hm.trans_le (radialAverage_lower_bound f r m hf hbound hz)).ne')

theorem straighten_contDiffOn (f : ℂ → ℝ) (r m : ℝ) (hf : ContDiffOn ℝ ∞ f (ball 0 r))
    (hm : 0 < m) (hbound : ∀ w ∈ ball 0 r, m ≤ f w) :
    ContDiffOn ℝ ∞ (straighten f) (ball 0 r) :=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn (radialFactor_contDiffOn f r m hf hm hbound)).mul contDiffOn_id

theorem radialFactor_sq_derivative (f : ℂ → ℝ) (r m : ℝ) (hf : ContDiffOn ℝ ∞ f (ball 0 r))
    (hm : 0 < m) (hbound : ∀ w ∈ ball 0 r, m ≤ f w) {z : ℂ} (hz : z ∈ ball 0 r) :
    (radialFactor f z)^2 = radialAverage f z ∧
      2*radialFactor f z*fderiv ℝ (radialFactor f) z z = fderiv ℝ (radialAverage f) z z := by
  have hpos (w : ℂ) (hw : w ∈ ball 0 r) : 0 < radialAverage f w :=
    hm.trans_le (radialAverage_lower_bound f r m hf hbound hw)
  have hs (w : ℂ) (hw : w ∈ ball 0 r) : (radialFactor f w)^2 = radialAverage f w :=
    Real.sq_sqrt (hpos w hw).le
  have hR : DifferentiableAt ℝ (radialFactor f) z :=
    (((radialFactor_contDiffOn f r m hf hm hbound) z hz).contDiffAt
      (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have heq : (fun w : ℂ ↦ (radialFactor f w)^2) =ᶠ[𝓝 z] radialAverage f :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hs
  have hd := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L z) (hR.hasFDerivAt.pow 2).fderiv
  rw [heq.fderiv_eq] at hd
  refine ⟨hs z hz,?_⟩
  convert! hd.symm using 1
  simp [smul_apply,smul_eq_mul]

theorem straighten_fderiv (f : ℂ → ℝ) (r m : ℝ) (hf : ContDiffOn ℝ ∞ f (ball 0 r))
    (hm : 0 < m) (hbound : ∀ w ∈ ball 0 r, m ≤ f w) {z : ℂ} (hz : z ∈ ball 0 r) (v : ℂ) :
    fderiv ℝ (straighten f) z v =
      (fderiv ℝ (radialFactor f) z v : ℂ)*z+(radialFactor f z : ℂ)*v := by
  have hR : DifferentiableAt ℝ (radialFactor f) z :=
    (((radialFactor_contDiffOn f r m hf hm hbound) z hz).contDiffAt
      (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have hc := Complex.ofRealCLM.hasFDerivAt.comp z hR.hasFDerivAt
  have H := hc.mul (hasFDerivAt_id z)
  have hh := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v) H.fderiv
  convert! hh using 1
  simp only [Function.comp_apply,id_eq,add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply,ContinuousLinearMap.id_apply,smul_eq_mul]
  ring

/-- Actual two-dimensional rank-one determinant calculation for ANY
continuous covector L. No radial/tangential derivative assumption. -/
theorem radial_determinant (R : ℝ) (L : ℂ →L[ℝ] ℝ) (z v w : ℂ) :
    planeArea ((L v : ℂ)*z+(R : ℂ)*v) ((L w : ℂ)*z+(R : ℂ)*w) =
      (R^2+R*L z)*planeArea v w := by
  have hC (x : ℂ) : x = x.re • (1 : ℂ)+x.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hL (x : ℂ) : L x = x.re*L 1+x.im*L Complex.I := by
    nth_rw 1 [hC x]
    simp only [map_add,map_smul,smul_eq_mul]
  simp only [hL v,hL w,hL z,planeArea,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- The constructed map pulls the constant STANDARD tensor back to the
ARBITRARY original smooth density on the same whole ball, including zero. -/
theorem straighten_standardForm (f : ℂ → ℝ) (r m : ℝ) (hf : ContDiffOn ℝ ∞ f (ball 0 r))
    (hm : 0 < m) (hbound : ∀ w ∈ ball 0 r, m ≤ f w) {z : ℂ} (hz : z ∈ ball 0 r) (v w : ℂ) :
    planeArea (fderiv ℝ (straighten f) z v) (fderiv ℝ (straighten f) z w) =
      f z*planeArea v w := by
  rw [straighten_fderiv f r m hf hm hbound hz,straighten_fderiv f r m hf hm hbound hz,
    radial_determinant]
  obtain ⟨hs,hd⟩ := radialFactor_sq_derivative f r m hf hm hbound hz
  have he := radialAverage_radialDerivative f r hf hz
  have hh : (radialFactor f z)^2+radialFactor f z*fderiv ℝ (radialFactor f) z z = f z := by
    rw [hs]
    nlinarith
  rw [hh]

/-- Invariance of the actual integral follows from the raw density's
actual circle invariance; no invariance of a supplied primitive is used. -/
theorem radialAverage_mul_unit (f : ℂ → ℝ) (r : ℝ)
    (hInv : ∀ (u : Circle) (z : ℂ), z ∈ ball 0 r → f ((u : ℂ)*z) = f z)
    (u : Circle) {z : ℂ} (hz : z ∈ ball 0 r) :
    radialAverage f ((u : ℂ)*z) = radialAverage f z := by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ I := by simpa only [uIcc_of_le zero_le_one,I] using ht
  have htz := smul_mem_ball hz ht'
  have hp : t • ((u : ℂ)*z) = (u : ℂ)*(t • z) := by simp [Complex.real_smul,mul_left_comm]
  change 2*t*f (t • ((u : ℂ)*z)) = 2*t*f (t • z)
  rw [hp,hInv u (t • z) htz]

theorem straighten_mul_unit (f : ℂ → ℝ) (r : ℝ)
    (hInv : ∀ (u : Circle) (z : ℂ), z ∈ ball 0 r → f ((u : ℂ)*z) = f z)
    (u : Circle) {z : ℂ} (hz : z ∈ ball 0 r) :
    straighten f ((u : ℂ)*z) = (u : ℂ)*straighten f z := by
  have hA := radialAverage_mul_unit f r hInv u hz
  simp only [straighten,radialFactor,hA]
  ring

end CannasHarness.Chapter28SurfaceRadialStraightening
