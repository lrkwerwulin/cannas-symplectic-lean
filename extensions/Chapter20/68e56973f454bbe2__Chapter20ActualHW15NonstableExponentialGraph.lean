import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

/-! The original graph question in Homework 15 (1), for the nonstable
parameters. The already verified stability threshold is not reproved. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology

namespace CannasHarness.Legendre.Ch20

theorem homework15_exp_plus_linear_strictMono {a : ℝ} (ha : 0 ≤ a) :
    StrictMono (fun x : ℝ => Real.exp x + a*x) := by
  intro x y hxy
  exact add_lt_add_of_lt_of_le (Real.exp_lt_exp.2 hxy) (mul_le_mul_of_nonneg_left hxy.le ha)

theorem homework15_exp_plus_linear_right_limit {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun x : ℝ => Real.exp x + a*x) atTop atTop := by
  apply tendsto_atTop_mono' _ _ Real.tendsto_exp_atTop
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  exact le_add_of_nonneg_right (mul_nonneg ha hx)

theorem homework15_exp_plus_linear_left_asymptote (a : ℝ) :
    Tendsto (fun x : ℝ => (Real.exp x + a*x) - a*x) atBot (𝓝 0) := by
  simpa only [add_sub_cancel_right] using Real.tendsto_exp_atBot

theorem homework15_exp_plus_positive_linear_left_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => Real.exp x + a*x) atBot atBot := by
  apply tendsto_atBot.2
  intro b
  filter_upwards [eventually_le_atBot (0 : ℝ),eventually_le_atBot ((b-1)/a)] with x hx hx'
  have hx₁ : Real.exp x ≤ 1 := (Real.exp_le_exp.2 hx).trans_eq Real.exp_zero
  have hx₂ : a*x ≤ b-1 := by
    simpa only [mul_comm] using (le_div_iff₀ ha).1 hx'
  exact (add_le_add hx₁ hx₂).trans (by linarith)

theorem homework15_exp_plus_zero_linear_range :
    Set.range (fun x : ℝ => Real.exp x + (0 : ℝ)*x) = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    simpa only [zero_mul,add_zero,mem_Ioi] using Real.exp_pos x
  · intro hy
    exact ⟨Real.log y,by simp only [zero_mul,add_zero,Real.exp_log hy]⟩

theorem homework15_exp_plus_positive_linear_range {a : ℝ} (ha : 0 < a) :
    Set.range (fun x : ℝ => Real.exp x + a*x) = univ := by
  let F : ℝ → ℝ := fun x => Real.exp x + a*x
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨u,hu⟩ := ((tendsto_atBot.1
    (homework15_exp_plus_positive_linear_left_limit ha)) y).exists
  obtain ⟨v,hv⟩ := ((tendsto_atTop.1
    (homework15_exp_plus_linear_right_limit ha.le)) y).exists
  have hM : StrictMono F := homework15_exp_plus_linear_strictMono ha.le
  have huv : u ≤ v := le_of_not_gt (fun h => not_lt_of_ge (hu.trans hv) (hM h))
  have hF : Continuous F := Real.continuous_exp.add (continuous_const.mul continuous_id)
  have hy : y ∈ F '' Icc u v := intermediate_value_Icc huv hF.continuousOn ⟨hu,hv⟩
  obtain ⟨x,_,he⟩ := hy
  exact ⟨x,he⟩

/-- The curve is increasing and lies strictly above its left asymptote.
It has a horizontal left limit at zero parameter; at every positive
parameter it has a slanted asymptote and its range is the whole line. -/
theorem homework15_nonstable_exp_graph {a : ℝ} (ha : 0 ≤ a) :
    StrictMono (fun x : ℝ => Real.exp x + a*x) ∧
    (∀ x : ℝ, a*x < Real.exp x + a*x) ∧
    Tendsto (fun x : ℝ => Real.exp x + a*x) atTop atTop ∧
    Tendsto (fun x : ℝ => (Real.exp x + a*x)-a*x) atBot (𝓝 0) ∧
    (a = 0 → Set.range (fun x : ℝ => Real.exp x + a*x) = Ioi 0 ∧
      Tendsto (fun x : ℝ => Real.exp x + a*x) atBot (𝓝 0)) ∧
    (0 < a → Set.range (fun x : ℝ => Real.exp x + a*x) = univ ∧
      Tendsto (fun x : ℝ => Real.exp x + a*x) atBot atBot) := by
  refine ⟨homework15_exp_plus_linear_strictMono ha,
      fun x => lt_add_of_pos_left _ (Real.exp_pos x),
      homework15_exp_plus_linear_right_limit ha,homework15_exp_plus_linear_left_asymptote a,?_,?_⟩
  · rintro rfl
    exact ⟨homework15_exp_plus_zero_linear_range,
      by simpa only [zero_mul,add_zero] using Real.tendsto_exp_atBot⟩
  · intro h
    exact ⟨homework15_exp_plus_positive_linear_range h,
      homework15_exp_plus_positive_linear_left_limit h⟩

#print axioms homework15_exp_plus_positive_linear_range
#print axioms homework15_nonstable_exp_graph
end CannasHarness.Legendre.Ch20
