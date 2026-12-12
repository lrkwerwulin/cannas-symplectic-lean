import NativeDHSmoothParameterHigher
import CannasHarness.Chapter28RadialScalarPotential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Actual radial area density integral, for an ARBITRARY smooth density.
No supplied primitive, radiality, Darboux chart, flow, or derivative formula.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Chapter28SurfaceRadialAverage
open NativeDHSmoothParameterIntegral NativeDHSmoothParameterHigher
open CannasHarness.Chapter28RadialScalarPotential

def areaIntegrand (f : ℂ → ℝ) (q : ℂ × ℝ) : ℝ := 2*q.2*f (q.2 • q.1)
def radialAverage (f : ℂ → ℝ) (z : ℂ) : ℝ := ∫t in (0 : ℝ)..1, areaIntegrand f (z,t)

theorem smul_mem_ball {z : ℂ} {r t : ℝ} (hz : z ∈ ball 0 r) (ht : t ∈ I) : t • z ∈ ball 0 r := by
  simpa only [radialPath,sub_zero,zero_add] using radialPath_mem_ball hz ht

theorem areaIntegrand_contDiffOn (f : ℂ → ℝ) (r : ℝ) (hf : ContDiffOn ℝ ∞ f (ball 0 r)) :
    ContDiffOn ℝ ∞ (areaIntegrand f) (ball 0 r ×ˢ I) := by
  have hP : ContDiff ℝ ∞ (fun q : ℂ × ℝ ↦ q.2 • q.1) := contDiff_snd.smul contDiff_fst
  exact (contDiff_const.mul contDiff_snd).contDiffOn.mul
    (hf.comp hP.contDiffOn (fun _ hq ↦ smul_mem_ball hq.1 hq.2))

theorem radialAverage_contDiffOn (f : ℂ → ℝ) (r : ℝ) (hf : ContDiffOn ℝ ∞ f (ball 0 r)) :
    ContDiffOn ℝ ∞ (radialAverage f) (ball 0 r) :=
  contDiffOn_parameter_integral isOpen_ball (areaIntegrand f) (areaIntegrand_contDiffOn f r hf)

@[simp] theorem radialAverage_zero (f : ℂ → ℝ) : radialAverage f 0 = f 0 := by
  unfold radialAverage areaIntegrand
  simp only [smul_zero]
  have h : (fun t : ℝ ↦ 2*t*f 0) = fun t ↦ (2*f 0)*t := by funext t;ring
  rw [h,intervalIntegral.integral_const_mul]
  norm_num [integral_id]
  ring

theorem areaIntegrand_spatialDerivative (f : ℂ → ℝ) (r : ℝ)
    (hf : ContDiffOn ℝ ∞ f (ball 0 r)) {z : ℂ} (hz : z ∈ ball 0 r)
    {t : ℝ} (ht : t ∈ I) (v : ℂ) :
    spatialDerivative (areaIntegrand f) (ball 0 r) (z,t) v =
      2*t*fderiv ℝ f (t • z) (t • v) := by
  have hF := (areaIntegrand_contDiffOn f r hf).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have hq : HasFDerivAt (fun y : ℂ ↦ (y,t)) (ContinuousLinearMap.inl ℝ ℂ ℝ) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const t z)
  have H₁ : HasFDerivAt (fun y : ℂ ↦ areaIntegrand f (y,t))
      (spatialDerivative (areaIntegrand f) (ball 0 r) (z,t)) z := by
    have H := (hF.differentiableOn one_ne_zero (z,t) ⟨hz,ht⟩).hasFDerivWithinAt
    have hMap : MapsTo (fun y : ℂ ↦ (y,t)) (ball 0 r) (ball 0 r ×ˢ I) := fun _ hy ↦ ⟨hy,ht⟩
    exact (H.comp z hq.hasFDerivWithinAt hMap).hasFDerivAt (isOpen_ball.mem_nhds hz)
  have hp := smul_mem_ball hz ht
  have hAt : DifferentiableAt ℝ f (t • z) :=
    ((hf _ hp).contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp)
  have hP : HasFDerivAt (fun y : ℂ ↦ t • y) (t • ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).const_smul t
  have H₂ := (hAt.hasFDerivAt.comp z hP).const_mul (2*t)
  have he := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) (H₁.unique H₂)
  convert! he using 1

/-- Radial derivative identity at every point, INCLUDING zero. The time
primitive is t² f(tz), so no polar-coordinate puncture is introduced. -/
theorem radialAverage_radialDerivative (f : ℂ → ℝ) (r : ℝ)
    (hf : ContDiffOn ℝ ∞ f (ball 0 r)) {z : ℂ} (hz : z ∈ ball 0 r) :
    radialAverage f z + (1/2 : ℝ)*fderiv ℝ (radialAverage f) z z = f z := by
  let F := areaIntegrand f
  let U : Set ℂ := ball 0 r
  have hF : ContDiffOn ℝ 1 F (U ×ˢ I) := (areaIntegrand_contDiffOn f r hf).of_le (by simp)
  have hD : ContinuousOn (spatialDerivative F U) (U ×ˢ I) :=
    (hF.continuousOn_fderivWithin (isOpen_ball.uniqueDiffOn.prod uniqueDiffOn_Icc_zero_one) le_rfl).clm_comp continuousOn_const
  have hDx : ContinuousOn (fun t : ℝ ↦ spatialDerivative F U (z,t)) I :=
    hD.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht ↦ ⟨hz,ht⟩)
  have hDI : IntervalIntegrable (fun t : ℝ ↦ spatialDerivative F U (z,t)) volume 0 1 :=
    hDx.intervalIntegrable_of_Icc zero_le_one
  have hEval : IntervalIntegrable (fun t : ℝ ↦ spatialDerivative F U (z,t) z) volume 0 1 :=
    ((ContinuousLinearMap.apply ℝ ℝ z).continuous.comp_continuousOn hDx).intervalIntegrable_of_Icc zero_le_one
  have hFx : ContinuousOn (fun t : ℝ ↦ F (z,t)) I :=
    hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht ↦ ⟨hz,ht⟩)
  have hFI : IntervalIntegrable (fun t : ℝ ↦ F (z,t)) volume 0 1 := hFx.intervalIntegrable_of_Icc zero_le_one
  have hFTC (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ ↦ s^2*f (s • z))
        (F (z,t)+(1/2 : ℝ)*spatialDerivative F U (z,t) z) t := by
    have ht' : t ∈ I := by simpa only [uIcc_of_le zero_le_one,I] using ht
    have hp := smul_mem_ball hz ht'
    have hAt : DifferentiableAt ℝ f (t • z) :=
      ((hf _ hp).contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp)
    have hP : HasDerivAt (fun s : ℝ ↦ s • z) z t := by
      simpa only [one_smul,id_eq] using (hasDerivAt_id t).smul_const z
    have he := ((hasDerivAt_id t).pow 2).mul (hAt.hasFDerivAt.comp_hasDerivAt t hP)
    rw [areaIntegrand_spatialDerivative f r hf hz ht']
    convert! he using 1
    simp only [map_smul,smul_eq_mul,F,areaIntegrand,id_eq,pow_one,Nat.cast_ofNat,Nat.reduceSub,Function.comp_apply,Pi.pow_apply]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hFTC (hFI.add (hEval.const_mul (1/2)))
  rw [intervalIntegral.integral_add hFI (hEval.const_mul (1/2)),intervalIntegral.integral_const_mul] at he
  have hDeriv := (hasFDerivAt_parameter_integral isOpen_ball F hF z hz).fderiv
  have hv := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L z) hDeriv
  rw [ContinuousLinearMap.intervalIntegral_apply hDI z] at hv
  change fderiv ℝ (radialAverage f) z z = _ at hv
  rw [hv]
  change (∫t in (0 : ℝ)..1,F (z,t)) + (1/2 : ℝ)*(∫t in (0 : ℝ)..1,spatialDerivative F U (z,t) z) = _
  simpa only [one_pow,one_smul,one_mul,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero] using he

/-- A lower bound on the original local density passes to the TRUE
integral, with the exact normalization ∫₀¹2t=1. -/
theorem radialAverage_lower_bound (f : ℂ → ℝ) (r m : ℝ)
    (hf : ContDiffOn ℝ ∞ f (ball 0 r)) (hm : ∀ w ∈ ball 0 r, m ≤ f w)
    {z : ℂ} (hz : z ∈ ball 0 r) : m ≤ radialAverage f z := by
  have hc : ContinuousOn (fun t : ℝ ↦ areaIntegrand f (z,t)) I :=
    (areaIntegrand_contDiffOn f r hf).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ ht ↦ ⟨hz,ht⟩)
  have hi : IntervalIntegrable (fun t : ℝ ↦ areaIntegrand f (z,t)) volume 0 1 := hc.intervalIntegrable_of_Icc zero_le_one
  have hlow : IntervalIntegrable (fun t : ℝ ↦ 2*t*m) volume 0 1 :=
    (show Continuous (fun t : ℝ ↦ 2*t*m) from by fun_prop).intervalIntegrable 0 1
  have hle := intervalIntegral.integral_mono_on zero_le_one hlow hi (fun t ht ↦
    mul_le_mul_of_nonneg_left (hm _ (smul_mem_ball hz ht)) (mul_nonneg (by norm_num) ht.1))
  have he : (∫t in (0 : ℝ)..1,2*t*m) = m := by
    have h : (fun t : ℝ ↦ 2*t*m) = fun t ↦ (2*m)*t := by funext t;ring
    rw [h,intervalIntegral.integral_const_mul]
    norm_num [integral_id]
    ring
  rw [he] at hle
  exact hle

end CannasHarness.Chapter28SurfaceRadialAverage
