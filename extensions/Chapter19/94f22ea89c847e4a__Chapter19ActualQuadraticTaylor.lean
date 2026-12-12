import CannasHarness.Chapter19ShortIntervalPoincare
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Variation.Ch19ActualQuadraticTaylor

/-- Native within-derivative FTC on any true subinterval, including a
zero-length one. No integral/derivative identity is supplied. -/
theorem actual_subinterval_FTC {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    (u : ℝ → A) (a b c d : ℝ) (hab : a < b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hu : ContDiffOn ℝ ∞ u (Icc a b)) :
    (∫ s in c..d, derivWithin u (Icc a b) s) = u d - u c := by
  have hv := hu.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by simp)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd
    (hu.continuousOn.mono (Icc_subset_Icc hac hdb)) ?_
    ((hv.mono (Icc_subset_Icc hac hdb)).intervalIntegrable_of_Icc hcd)
  intro s hs
  exact ((hu.differentiableOn (by simp) s ⟨(hac.trans hs.1.le), hs.2.le.trans hdb⟩).hasDerivWithinAt).hasDerivAt
    (Icc_mem_nhds (lt_of_le_of_lt hac hs.1) (lt_of_lt_of_le hs.2 hdb))

/-- ACTUAL scalar quadratic Taylor lower bound from an ACTUAL uniform
second within-derivative bound, proved by two native FTC integrals.
This is not a presumed Taylor remainder formula. -/
theorem actual_quadratic_lower_bound (φ : ℝ → ℝ) (q : ℝ)
    (hφ : ContDiffOn ℝ ∞ φ (Icc (0 : ℝ) 1))
    (hsecond : ∀ s ∈ Icc (0 : ℝ) 1, 2 * q ≤ derivWithin (derivWithin φ (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) s) :
    φ 0 + derivWithin φ (Icc (0 : ℝ) 1) 0 + q ≤ φ 1 := by
  let g := derivWithin φ (Icc (0 : ℝ) 1)
  let v := derivWithin g (Icc (0 : ℝ) 1)
  have hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1) := hφ.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)
  have hv : ContinuousOn v (Icc (0 : ℝ) 1) := hg.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)
  have hfirst (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : g 0 + 2 * q * s ≤ g s := by
    have hFTC := actual_subinterval_FTC g 0 1 0 s zero_lt_one le_rfl hs.1 hs.2 hg
    have h := intervalIntegral.integral_mono_on hs.1
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => 2 * q) volume 0 s)
      ((hv.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1)
      (fun t ht => hsecond t ⟨ht.1, ht.2.trans hs.2⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    change (s - 0) * (2 * q) ≤ ∫ t in 0..s, v t at h
    change (∫ t in 0..s, v t) = g s - g 0 at hFTC
    linarith
  have hFTC := actual_subinterval_FTC φ 0 1 0 1 zero_lt_one le_rfl zero_le_one le_rfl hφ
  have hpoly : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => g 0 * x + q * x ^ 2) (g 0 + 2 * q * s) s := by
    intro s _
    have hd : HasDerivAt (fun x : ℝ => g 0 * x + q * x ^ 2) (g 0 * 1 + q * (2 * s ^ (2 - 1) * 1)) s := by
      simpa only [Pi.add_apply, Pi.mul_apply, id_eq] using! ((hasDerivAt_id s).const_mul (g 0)).add (((hasDerivAt_id s).pow 2).const_mul q)
    convert hd using 1
    ring
  have hi : IntervalIntegrable (fun s : ℝ => g 0 + 2 * q * s) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (show ContinuousOn (fun x : ℝ => g 0 * x + q * x ^ 2) (Icc 0 1) by fun_prop)
    (fun s hs => hpoly s (Ioo_subset_Icc_self hs)) hi
  have h := intervalIntegral.integral_mono_on zero_le_one hi
    (hg.continuousOn.intervalIntegrable_of_Icc (μ := volume) zero_le_one) hfirst
  have hpolyval : (∫ s : ℝ in 0..1, g 0 + 2 * q * s) = g 0 + q := by simpa using hint
  rw [hpolyval] at h
  change (∫ s in 0..1, g s) = φ 1 - φ 0 at hFTC
  change φ 0 + g 0 + q ≤ φ 1
  linarith

#print axioms actual_subinterval_FTC
#print axioms actual_quadratic_lower_bound
end CannasHarness.Variation.Ch19ActualQuadraticTaylor
