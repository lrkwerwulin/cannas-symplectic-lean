import CannasHarness.CodexAIGCLegendre
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.Compact

/-! # The exponential and quadratic stability examples
Cannas da Silva §20.1, physical PDF 129:b010.
Stability uses the accepted erratum-corrected cocompact coercivity condition. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace CannasHarness.Legendre.Ch20

/-- The exponential plus a linear perturbation in the printed example. -/
def exponentialLinear (a x : ℝ) : ℝ := Real.exp x + a * x

/-- The quadratic plus a linear perturbation in the printed example. -/
def quadraticLinear (a x : ℝ) : ℝ := x ^ 2 + a * x

private theorem hessianFormula {F d : ℝ → ℝ} {x u r : ℝ}
    (h₁ : ∀ y : ℝ, HasDerivAt F (d y) y) (h₂ : HasDerivAt d r x) :
    hessianQuadratic F x u = r * u ^ 2 := by
  let T := (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hF : fderiv ℝ F = T ∘ d := by
    funext y
    exact (h₁ y).hasFDerivAt.fderiv
  unfold hessianQuadratic
  rw [hF, (T.hasFDerivAt.comp x h₂.hasFDerivAt).fderiv]
  change u * (u * r) = _
  ring

theorem exponentialLinear_hessianPositive (a : ℝ) :
    HessianPositive (exponentialLinear a) := by
  refine ⟨by unfold exponentialLinear; fun_prop, fun x u hu ↦ ?_⟩
  rw [hessianFormula (d := fun y ↦ Real.exp y + a)
    (fun y ↦ by
      have h := (Real.hasDerivAt_exp y).add ((hasDerivAt_id y).const_mul a)
      change HasDerivAt (exponentialLinear a) (Real.exp y + a * 1) y at h
      rwa [mul_one] at h)
    ((Real.hasDerivAt_exp x).add_const a)]
  exact mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hu)

theorem quadraticLinear_hessianPositive (a : ℝ) :
    HessianPositive (quadraticLinear a) := by
  refine ⟨by unfold quadraticLinear; fun_prop, fun x u hu ↦ ?_⟩
  rw [hessianFormula (d := fun y ↦ 2 * y + a)
    (fun y ↦ by
      have h := ((hasDerivAt_id y).pow 2).add ((hasDerivAt_id y).const_mul a)
      change HasDerivAt (quadraticLinear a) ((2 : ℕ) * y ^ (2 - 1 : ℕ) * 1 + a * 1) y at h
      norm_num at h
      exact h)
    (by simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).add_const a)]
  exact mul_pos (by norm_num) (sq_pos_of_ne_zero hu)

private theorem exponentialLinear_atTop (a : ℝ) :
    Tendsto (exponentialLinear a) atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_id
  have h := (tendsto_atTop.mp (Real.tendsto_exp_div_pow_atTop 1)) (|a| + 1)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 < x := by linarith
  have hbound := (le_div_iff₀ hx0).mp (by simpa using hx)
  have ha := neg_abs_le a
  change x ≤ Real.exp x + a * x
  nlinarith [mul_nonneg (show 0 ≤ |a| + a by linarith) hx0.le]

theorem exponentialLinear_stable_iff (a : ℝ) :
    IsStable (exponentialLinear a) ↔ a < 0 := by
  rw [IsStable, and_iff_right (exponentialLinear_hessianPositive a), cocompact_eq_atBot_atTop,
    tendsto_sup]
  refine ⟨fun h ↦ ?_, fun ha ↦ ⟨?_, exponentialLinear_atTop a⟩⟩
  · by_contra hn
    have he := (tendsto_atTop.mp h.1) (2 : ℝ)
    have hfalse : ∀ᶠ x : ℝ in atBot, False := by
      filter_upwards [he, eventually_le_atBot (0 : ℝ)] with x hx h0
      change 2 ≤ Real.exp x + a * x at hx
      have hexp : Real.exp x ≤ 1 := by simpa using Real.exp_le_exp.mpr h0
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt hn) h0]
    obtain ⟨_, h⟩ := hfalse.exists
    exact h
  · apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_le_atBot (b / a)] with x hx
    have ha' : b ≤ a * x := by
      have hh := (le_div_iff_of_neg ha).mp hx
      linarith
    exact ha'.trans (le_add_of_nonneg_left (Real.exp_nonneg _))

theorem quadraticLinear_stable (a : ℝ) : IsStable (quadraticLinear a) := by
  refine ⟨quadraticLinear_hessianPositive a, ?_⟩
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  constructor
  · apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_le_atBot (- (|a| + |b| + 1))] with x hx
    have hxa : 0 ≤ -(x + a) - 1 := by linarith [le_abs_self a, abs_nonneg b]
    have hxb : b ≤ -x := by linarith [le_abs_self b, abs_nonneg a]
    have hx0 : 0 ≤ -x := by linarith [abs_nonneg a, abs_nonneg b]
    change b ≤ x ^ 2 + a * x
    nlinarith [mul_nonneg hxa hx0]
  · apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (|a| + |b| + 1)] with x hx
    have hxa : 0 ≤ x + a - 1 := by linarith [neg_abs_le a, abs_nonneg b]
    have hxb : b ≤ x := by linarith [le_abs_self b, abs_nonneg a]
    have hx0 : 0 ≤ x := by linarith [abs_nonneg a, abs_nonneg b]
    change b ≤ x ^ 2 + a * x
    nlinarith [mul_nonneg hxa hx0]

#print axioms exponentialLinear_stable_iff
#print axioms quadraticLinear_stable
#print axioms exponentialLinear_hessianPositive
#print axioms quadraticLinear_hessianPositive
end CannasHarness.Legendre.Ch20
