import CannasHarness.Chapter19ActualSharpFixedEndpointWirtinger
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A genuine smooth attaining mode on every interval, proving the
coefficient in the author's inequality cannot be increased. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped ContDiff Interval

namespace CannasHarness.Variation.SharpWirtinger

def ch19DirichletSine (a b t : ℝ) : ℝ := Real.sin ((Real.pi/(b-a))*(t-a))

theorem ch19_actual_dirichlet_sine_attains {a b : ℝ} (hab : a < b) :
    let f := ch19DirichletSine a b
    ContDiff ℝ ∞ f ∧ f a = 0 ∧ f b = 0 ∧
    (∫ t in a..b, (f t)^2) = (b-a)/2 ∧
      (∫ t in a..b, (derivWithin f (Icc a b) t)^2) =
        (Real.pi^2/(b-a)^2)*(∫ t in a..b, (f t)^2) := by
  let k := Real.pi/(b-a)
  let θ := fun t : ℝ => k*(t-a)
  let f := ch19DirichletSine a b
  let g := fun t : ℝ => Real.cos (θ t)
  have hkA : θ a = 0 := by simp [θ]
  have hkB : θ b = Real.pi := (div_mul_cancel₀ _ (sub_pos.mpr hab).ne')
  have hfa : f a = 0 := by change Real.sin (θ a) = 0; rw [hkA,Real.sin_zero]
  have hfb : f b = 0 := by change Real.sin (θ b) = 0; rw [hkB,Real.sin_pi]
  have hθ : ContDiff ℝ ∞ θ :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hf : ContDiff ℝ ∞ f := Real.contDiff_sin.comp hθ
  have hg : ContDiff ℝ ∞ g := Real.contDiff_cos.comp hθ
  have hdθ (t : ℝ) : HasDerivAt θ k t := by
    have h := ((hasDerivAt_id t).sub_const a).const_mul k
    simp only [id_eq,mul_one] at h
    change HasDerivAt θ k t at h
    exact h
  have hdf (t : ℝ) : HasDerivAt f (k*g t) t := by
    have he := (Real.hasDerivAt_sin (θ t)).comp t (hdθ t)
    change HasDerivAt f (g t*k) t at he
    rwa [mul_comm] at he
  have hdg (t : ℝ) : HasDerivAt g (-k*f t) t := by
    have he := (Real.hasDerivAt_cos (θ t)).comp t (hdθ t)
    change HasDerivAt g (-f t*k) t at he
    convert he using 1
    ring
  have hD (t : ℝ) (ht : t ∈ Icc a b) :
      derivWithin f (Icc a b) t = k*g t :=
    (hdf t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)
  have hproduct (t : ℝ) :
      HasDerivAt (fun s : ℝ => f s*g s) (k*((g t)^2-(f t)^2)) t := by
    have H := (hdf t).fun_mul (hdg t)
    have he : (k*g t)*g t+f t*(-k*f t) = k*((g t)^2-(f t)^2) := by ring
    rwa [he] at H
  have hiF := (hf.continuous.continuousOn.pow 2).intervalIntegrable_of_Icc (μ := volume) hab.le
  have hiG := (hg.continuous.continuousOn.pow 2).intervalIntegrable_of_Icc (μ := volume) hab.le
  have hdiff : (∫ t in a..b, k*((g t)^2-(f t)^2)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      (hf.continuous.continuousOn.mul hg.continuous.continuousOn) (fun t _ => hproduct t) ((hiG.sub hiF).const_mul k)]
    simp [hfa,hfb]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hiG hiF] at hdiff
  have hGFeq : (∫ t in a..b, (g t)^2) = ∫ t in a..b, (f t)^2 := by
    have hk : 0 < k := div_pos Real.pi_pos (sub_pos.mpr hab)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hk.ne')
  have hsum : (∫ t in a..b, (g t)^2) + (∫ t in a..b, (f t)^2) = b-a := by
    rw [← intervalIntegral.integral_add hiG hiF]
    have hh : (∫ t in a..b, (g t)^2+(f t)^2) = ∫ _ in a..b, (1:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t _
      change (Real.cos (θ t))^2+(Real.sin (θ t))^2 = 1
      rw [add_comm,Real.sin_sq_add_cos_sq]
    rw [hh,intervalIntegral.integral_const,smul_eq_mul,mul_one]
  have hmass : (∫ t in a..b, (f t)^2) = (b-a)/2 := by linarith
  change ContDiff ℝ ∞ f ∧ f a = 0 ∧ f b = 0 ∧ _ ∧ _
  refine ⟨hf,hfa,hfb,hmass,?_⟩
  calc
    (∫ t in a..b, (derivWithin f (Icc a b) t)^2) = ∫ t in a..b, k^2*(g t)^2 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab.le]
      intro t ht
      change (derivWithin f (Icc a b) t)^2 = k^2*(g t)^2
      rw [hD t ht,mul_pow]
    _ = k^2*(∫ t in a..b, (g t)^2) := intervalIntegral.integral_const_mul (k^2) (fun t => (g t)^2)
    _ = _ := by rw [hGFeq]; simp only [k,div_pow,f]

theorem ch19_actual_wirtinger_coefficient_is_optimal {a b L : ℝ} (hab : a < b)
    (hL : Real.pi^2/(b-a)^2 < L) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f a = 0 ∧ f b = 0 ∧
      (∫ t in a..b, (derivWithin f (Icc a b) t)^2) < L*(∫ t in a..b, (f t)^2) := by
  obtain ⟨hf,ha,hb,hm,he⟩ := ch19_actual_dirichlet_sine_attains hab
  refine ⟨ch19DirichletSine a b,hf,ha,hb,?_⟩
  rw [he]
  exact mul_lt_mul_of_pos_right hL (by rw [hm]; exact half_pos (sub_pos.mpr hab))

#print axioms ch19_actual_dirichlet_sine_attains
#print axioms ch19_actual_wirtinger_coefficient_is_optimal
end CannasHarness.Variation.SharpWirtinger
