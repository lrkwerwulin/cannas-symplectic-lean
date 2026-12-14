import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual fixed-endpoint integration of the regular square-completion identity. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped ContDiff Interval Topology

namespace CannasHarness.Variation.SharpWirtinger

/-- A regular real logarithmic ground-state derivative suffices on the
entire closed interval. No boundary singularities or extension of F. -/
theorem ch19_integral_lower_from_riccati {a b κ : ℝ} {f p : ℝ → ℝ}
    (hab : a < b) (hf : ContDiffOn ℝ 1 f (Icc a b)) (ha : f a = 0) (hb : f b = 0)
    (hp : ∀ t ∈ Icc a b, HasDerivAt p (-(κ^2) - (p t)^2) t) :
    κ^2 * (∫ t in a..b, (f t)^2) ≤
      ∫ t in a..b, (derivWithin f (Icc a b) t)^2 := by
  let g := derivWithin f (Icc a b)
  let Q := fun t : ℝ => (g t-p t*f t)^2
  let B := fun t : ℝ => (-(κ^2)-(p t)^2)*(f t)^2 + p t*(2*f t*g t)
  have hfc : ContinuousOn f (Icc a b) := hf.continuousOn
  have hgc : ContinuousOn g (Icc a b) := hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hpc : ContinuousOn p (Icc a b) := fun t ht => (hp t ht).continuousAt.continuousWithinAt
  have hQc : ContinuousOn Q (Icc a b) := (hgc.sub (hpc.mul hfc)).pow 2
  have hBc : ContinuousOn B (Icc a b) :=
    ((continuousOn_const.sub (hpc.pow 2)).mul (hfc.pow 2)).add
      (hpc.mul ((continuousOn_const.mul hfc).mul hgc))
  have hd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (fun s : ℝ => p s*(f s)^2) (B t) t := by
    have hi := Ioo_subset_Icc_self ht
    have hdf : HasDerivAt f (g t) t :=
      ((hf.differentiableOn (by simp) t hi).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hdq : HasDerivAt (fun s : ℝ => (f s)^2) (2*f t*g t) t := by
      simpa only [Nat.cast_ofNat, show (2:ℕ)-1=1 by decide,pow_one] using hdf.fun_pow 2
    exact (hp t hi).fun_mul hdq
  have hiG := (hgc.pow 2).intervalIntegrable_of_Icc (μ := volume) hab.le
  have hiF := (hfc.pow 2).intervalIntegrable_of_Icc (μ := volume) hab.le
  have hiB := hBc.intervalIntegrable_of_Icc (μ := volume) hab.le
  have hBzero : (∫ t in a..b, B t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le (hpc.mul (hfc.pow 2)) hd hiB]
    simp [ha,hb]
  have hQnonneg : 0 ≤ ∫ t in a..b, Q t :=
    intervalIntegral.integral_nonneg hab.le (fun t _ => sq_nonneg (g t-p t*f t))
  have h : (∫ t in a..b, (g t)^2 - κ^2*(f t)^2) = ∫ t in a..b, Q t+B t := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [Q,B]
    ring
  rw [intervalIntegral.integral_sub hiG (hiF.const_mul (κ^2)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hQc.intervalIntegrable_of_Icc hab.le) hiB, hBzero] at h
  change _ ≤ ∫ t in a..b, (g t)^2
  linarith

#print axioms ch19_integral_lower_from_riccati
end CannasHarness.Variation.SharpWirtinger
