import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! Actual one-variable derivatives for Cannas HW15(1). A positive
second derivative makes the tangent line a strict global lower
support, and opposite first-derivative signs imply the two limits. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter
namespace CannasHarness.Smooth.HW15Scalar

theorem actual_scalar_deriv_strictMono {f : ℝ → ℝ}
    (hstrict : ∀ x : ℝ, 0 < deriv (deriv f) x) : StrictMono (deriv f) :=
  strictMono_of_deriv_pos hstrict

theorem actual_scalar_strict_tangent_support {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hstrict : ∀ x : ℝ, 0 < deriv (deriv f) x)
    {a x : ℝ} (hne : x ≠ a) :
    f a + deriv f a * (x - a) < f x := by
  have hd := actual_scalar_deriv_strictMono hstrict
  rcases lt_or_gt_of_ne hne with hxa | hax
  · obtain ⟨c,hc,hm⟩ := exists_deriv_eq_slope f hxa hf.continuous.continuousOn hf.differentiableOn
    have hp : 0 < a - x := sub_pos.mpr hxa
    have he := (eq_div_iff hp.ne').mp hm
    have hs := mul_lt_mul_of_pos_right (hd hc.2) hp
    nlinarith only [he,hs]
  · obtain ⟨c,hc,hm⟩ := exists_deriv_eq_slope f hax hf.continuous.continuousOn hf.differentiableOn
    have hp : 0 < x - a := sub_pos.mpr hax
    have he := (eq_div_iff hp.ne').mp hm
    have hs := mul_lt_mul_of_pos_right (hd hc.1) hp
    nlinarith only [he,hs]

theorem actual_scalar_tangent_support {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hstrict : ∀ x : ℝ, 0 < deriv (deriv f) x) (a x : ℝ) :
    f a + deriv f a * (x - a) ≤ f x := by
  rcases eq_or_ne x a with rfl | hne
  · simp
  · exact (actual_scalar_strict_tangent_support hf hstrict hne).le

theorem actual_scalar_critical_strict_min {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hstrict : ∀ x : ℝ, 0 < deriv (deriv f) x)
    {a : ℝ} (ha : deriv f a = 0) :
    ∀ x : ℝ, x ≠ a → f a < f x := by
  intro x hx
  simpa only [ha,zero_mul,add_zero] using actual_scalar_strict_tangent_support hf hstrict hx

theorem actual_scalar_right_tail_of_positive_deriv {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hstrict : ∀ x : ℝ, 0 < deriv (deriv f) x)
    {a : ℝ} (ha : 0 < deriv f a) : Tendsto f atTop atTop := by
  apply tendsto_atTop.2
  intro B
  apply eventually_atTop.2
  refine ⟨a + (B - f a) / deriv f a,?_⟩
  intro x hx
  have hk : (B - f a) / deriv f a ≤ x - a := by linarith only [hx]
  have hm := (div_le_iff₀ ha).mp hk
  calc
    B ≤ f a + deriv f a * (x - a) := by nlinarith only [hm]
    _ ≤ f x := actual_scalar_tangent_support hf hstrict a x

theorem actual_scalar_left_tail_of_negative_deriv {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hstrict : ∀ x : ℝ, 0 < deriv (deriv f) x)
    {a : ℝ} (ha : deriv f a < 0) : Tendsto f atBot atTop := by
  apply tendsto_atTop.2
  intro B
  apply eventually_atBot.2
  refine ⟨a - (B - f a) / (-deriv f a),?_⟩
  intro x hx
  have hk : (B - f a) / (-deriv f a) ≤ a - x := by linarith only [hx]
  have hm := (div_le_iff₀ (neg_pos.mpr ha)).mp hk
  calc
    B ≤ f a + deriv f a * (x - a) := by nlinarith only [hm]
    _ ≤ f x := actual_scalar_tangent_support hf hstrict a x

theorem actual_scalar_two_tails_of_critical {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hstrict : ∀ x : ℝ, 0 < deriv (deriv f) x)
    {a : ℝ} (ha : deriv f a = 0) : Tendsto f atBot atTop ∧ Tendsto f atTop atTop := by
  have hm := actual_scalar_deriv_strictMono hstrict
  have hleft : deriv f (a-1) < deriv f a := hm (sub_lt_self a zero_lt_one)
  have hright : deriv f a < deriv f (a+1) := hm (lt_add_of_pos_right a zero_lt_one)
  rw [ha] at hleft hright
  exact ⟨actual_scalar_left_tail_of_negative_deriv hf hstrict hleft,
    actual_scalar_right_tail_of_positive_deriv hf hstrict hright⟩

#print axioms actual_scalar_deriv_strictMono
#print axioms actual_scalar_strict_tangent_support
#print axioms actual_scalar_critical_strict_min
#print axioms actual_scalar_right_tail_of_positive_deriv
#print axioms actual_scalar_left_tail_of_negative_deriv
#print axioms actual_scalar_two_tails_of_critical

end CannasHarness.Smooth.HW15Scalar
