import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cannas, Homework 14 (3), and its exact action-variance input.
The derivative here is the genuine real derivative on the closed interval;
nothing about the minimizing clock is inferred from a sampled trajectory. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval

namespace CannasHarness.Smooth.Ch19HW14

/-- Squared-speed gap from the prescribed average. -/
theorem integral_speed_square_gap {a b c : ℝ} {v : ℝ → ℝ} (hab : a < b)
    (hv : ContinuousOn v (Icc a b)) (hmean : (∫ t in a..b, v t) = (b-a)*c) :
    (∫ t in a..b, v t ^ 2) =
      (b-a)*c^2 + ∫ t in a..b, (v t - c)^2 := by
  have h₁ := (hv.pow 2).intervalIntegrable_of_Icc (μ := volume) hab.le
  have h₂ : IntervalIntegrable (fun t : ℝ => (2*c)*v t) volume a b :=
    (continuousOn_const.mul hv).intervalIntegrable_of_Icc hab.le
  have h₃ := (continuousOn_const : ContinuousOn (fun _ : ℝ => c^2) (Icc a b))
    |>.intervalIntegrable_of_Icc (μ := volume) hab.le
  have hs : (∫ t in a..b, (v t-c)^2) = ∫ t in a..b, (v t^2-(2*c)*v t)+c^2 := by
    apply intervalIntegral.integral_congr
    intro t _
    ring
  have hadd := intervalIntegral.integral_add (h₁.sub h₂) h₃
  have hsub := intervalIntegral.integral_sub h₁ h₂
  have hmul := intervalIntegral.integral_const_mul (a := a) (b := b) (μ := volume) (2*c) v
  rw [hs, hadd, hsub, hmul, hmean, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Equality in the sharp squared-speed inequality is pointwise, including both endpoints. -/
theorem integral_speed_square_eq_iff {a b c : ℝ} {v : ℝ → ℝ} (hab : a < b)
    (hv : ContinuousOn v (Icc a b)) (hmean : (∫ t in a..b, v t) = (b-a)*c) :
    (b-a)*c^2 ≤ (∫ t in a..b, v t^2) ∧
      ((∫ t in a..b, v t^2) = (b-a)*c^2 ↔ EqOn v (fun _ => c) (Icc a b)) := by
  have he := integral_speed_square_gap hab hv hmean
  have hnon : 0 ≤ ∫ t in a..b, (v t-c)^2 :=
    intervalIntegral.integral_nonneg hab.le (fun t _ => sq_nonneg (v t-c))
  refine ⟨by linarith,?_⟩
  constructor
  · intro h t ht
    by_contra hn
    have hp : 0 < (v t - c)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
    have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      (f := fun _ => (0:ℝ)) (g := fun s => (v s-c)^2) continuousOn_const
      ((hv.sub continuousOn_const).pow 2) (fun s _ => sq_nonneg (v s-c)) ⟨t,ht,hp⟩
    rw [intervalIntegral.integral_zero] at hi
    linarith
  · intro h
    have hi : (∫ t in a..b, (v t-c)^2) = 0 := by
      rw [← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab.le]
      intro t ht
      have h' : v t = c := h ht
      simp [h']
    linarith

private theorem clock_deriv_at_interior {a b : ℝ} {τ dτ : ℝ → ℝ}
    (hτ : ∀ t ∈ Icc a b, HasDerivWithinAt τ (dτ t) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Ioo a b) : HasDerivAt τ (dτ t) t :=
  (hτ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- The full sharp assertion of Homework 14 (3). Monotonicity is not needed for this integral
inequality; it is needed when the clock is used as an oriented change of parameter. -/
theorem homework14_clock_square {a b : ℝ} {τ dτ : ℝ → ℝ} (hab : a < b)
    (hτc : ContinuousOn τ (Icc a b))
    (hτ : ∀ t ∈ Icc a b, HasDerivWithinAt τ (dτ t) (Icc a b) t)
    (hdτ : ContinuousOn dτ (Icc a b)) (ha : τ a = a) (hb : τ b = b) :
    b-a ≤ (∫ t in a..b, dτ t^2) ∧
      ((∫ t in a..b, dτ t^2) = b-a ↔ EqOn dτ (fun _ => 1) (Icc a b)) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hτc
    (fun _ ht => clock_deriv_at_interior hτ ht)
    (hdτ.intervalIntegrable_of_Icc (μ := volume) hab.le)
  rw [ha,hb] at h
  have hmean : (∫ t in a..b, dτ t) = (b-a)*1 := by simpa only [mul_one] using h
  simpa only [one_pow, mul_one] using integral_speed_square_eq_iff hab hdτ hmean

/-- The derivative equality criterion on the entire closed interval is equivalent to
fixing every time, not only the two endpoints. -/
theorem homework14_clock_derivative_one_iff_id {a b : ℝ} {τ dτ : ℝ → ℝ} (hab : a < b)
    (hτc : ContinuousOn τ (Icc a b))
    (hτ : ∀ t ∈ Icc a b, HasDerivWithinAt τ (dτ t) (Icc a b) t)
    (hdτ : ContinuousOn dτ (Icc a b)) (ha : τ a = a) :
    EqOn dτ (fun _ => 1) (Icc a b) ↔ EqOn τ id (Icc a b) := by
  constructor
  · intro h x hx
    have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2
    have hg := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 (hτc.mono hsub)
      (fun t ht => clock_deriv_at_interior hτ ⟨ht.1,ht.2.trans_le hx.2⟩)
      ((hdτ.mono hsub).intervalIntegrable_of_Icc (μ := volume) hx.1)
    have hI : (∫ t in a..x, dτ t) = ∫ _ in a..x, (1:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hx.1]
      exact fun _ ht => h (hsub ht)
    rw [hI,intervalIntegral.integral_const,smul_eq_mul,mul_one,ha] at hg
    exact (sub_left_inj.mp hg).symm
  · intro h t ht
    have hu := uniqueDiffOn_Icc hab t ht
    have hd := (hτ t ht).derivWithin hu
    have hi := ((hasDerivAt_id t).hasDerivWithinAt (s := Icc a b)).derivWithin hu
    exact hd.symm.trans ((derivWithin_congr h (h ht)).trans hi)

#print axioms integral_speed_square_gap
#print axioms integral_speed_square_eq_iff
#print axioms homework14_clock_square
#print axioms homework14_clock_derivative_one_iff_id

end CannasHarness.Smooth.Ch19HW14
