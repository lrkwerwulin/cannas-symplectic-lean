import CannasHarness.Chapter19ActualHarmonicUnitMassAction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A real, smooth, fixed-endpoint variation lowers the exact printed
action, even arbitrarily near the resting Newton solution in the
uniform position-and-velocity norm. This is not a claim about the
book's separate sufficiently-short-interval theorem. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped RealInnerProductSpace ContDiff Interval
namespace CannasHarness.Smooth.Ch19LeastAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def polynomialProfile (t : ℝ) : ℝ := t * (1 - t)

def polynomialCompetitor (ε : ℝ) (u : E) (t : ℝ) : E := (ε * polynomialProfile t) • u

private theorem polynomial_profile_derivative (t : ℝ) :
    HasDerivAt polynomialProfile (1 - 2 * t) t := by
  unfold polynomialProfile
  have hd := (hasDerivAt_id' t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t))
  refine hd.congr_deriv ?_
  change 1 * (1 - t) + t * (0 - 1) = 1 - 2 * t
  ring

theorem actual_polynomial_competitor_smooth_endpoints (ε : ℝ) (u : E) :
    ContDiff ℝ ∞ (polynomialCompetitor ε u) ∧
      polynomialCompetitor ε u 0 = 0 ∧ polynomialCompetitor ε u 1 = 0 := by
  have hf : ContDiff ℝ ∞ polynomialProfile := contDiff_id.mul (contDiff_const.sub contDiff_id)
  exact ⟨(contDiff_const.mul hf).smul contDiff_const,by simp [polynomialCompetitor,polynomialProfile],
    by simp [polynomialCompetitor,polynomialProfile]⟩

theorem actual_polynomial_competitor_velocity (ε : ℝ) (u : E) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (polynomialCompetitor ε u) (Icc 0 1) t = (ε * (1 - 2 * t)) • u :=
  (((polynomial_profile_derivative t).const_mul ε).smul_const u).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one t ht)

private def actionKernel (t : ℝ) : ℝ :=
  (1/2 : ℝ) * (1 - 2*t)^2 - 6 * (polynomialProfile t)^2

private def actionPrimitive (t : ℝ) : ℝ :=
  t / 2 - t^2 - (4/3 : ℝ)*t^3 + 3*t^4 - (6/5 : ℝ)*t^5

private theorem action_primitive_derivative (t : ℝ) : HasDerivAt actionPrimitive (actionKernel t) t := by
  have ht := hasDerivAt_id' t
  unfold actionPrimitive
  have hd := ((((ht.div_const 2).sub (ht.pow 2)).sub ((ht.pow 3).const_mul (4/3 : ℝ))).add
    ((ht.pow 4).const_mul 3)).sub ((ht.pow 5).const_mul (6/5 : ℝ))
  refine hd.congr_deriv ?_
  unfold actionKernel polynomialProfile
  norm_num
  ring

private theorem actual_action_kernel_integral : (∫ t in (0 : ℝ)..1, actionKernel t) = -(1/30 : ℝ) := by
  have hc : Continuous actionKernel := by
    unfold actionKernel polynomialProfile
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => action_primitive_derivative t)
    (hc.intervalIntegrable 0 1)]
  norm_num [actionPrimitive]

theorem actual_polynomial_competitor_action (ε : ℝ) {u : E} (hu : ‖u‖ = 1) :
    actualHarmonicAction (polynomialCompetitor ε u) = -(ε ^ 2 / 30) := by
  unfold actualHarmonicAction
  calc
    _ = ∫ t in (0 : ℝ)..1, ε^2 * actionKernel t := by
      apply intervalIntegral.integral_congr
      intro t ht
      have h : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
      change (1/2 : ℝ) * ‖derivWithin (polynomialCompetitor ε u) (Icc 0 1) t‖^2 -
        actualHarmonicPotential (polynomialCompetitor ε u t) = ε^2 * actionKernel t
      rw [actual_polynomial_competitor_velocity ε u h]
      simp only [polynomialCompetitor, actualHarmonicPotential, norm_smul, hu, mul_one,
        Real.norm_eq_abs, mul_pow, sq_abs]
      unfold actionKernel
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, actual_action_kernel_integral]
      ring

theorem actual_polynomial_competitor_uniform_bound (ε : ℝ) {u : E} (hu : ‖u‖ = 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖polynomialCompetitor ε u t‖ ≤ |ε| ∧
    ‖derivWithin (polynomialCompetitor ε u) (Icc 0 1) t‖ ≤ |ε| := by
  have h₀ : 0 ≤ t := ht.1
  have h₁ : t ≤ 1 := ht.2
  have hφ : |polynomialProfile t| ≤ 1 := by
    unfold polynomialProfile
    have hnon : 0 ≤ t * (1-t) := mul_nonneg h₀ (sub_nonneg.mpr h₁)
    rw [abs_of_nonneg hnon]
    exact (mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h₁)).trans
      (by rw [one_mul]; linarith only [h₀])
  have hd : |1 - 2*t| ≤ 1 := abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₀]⟩
  constructor
  · simpa only [polynomialCompetitor, norm_smul, Real.norm_eq_abs, hu, mul_one, abs_mul] using
      (mul_le_mul_of_nonneg_left hφ (abs_nonneg ε) : |ε| * |polynomialProfile t| ≤ |ε| * 1)
  · rw [actual_polynomial_competitor_velocity ε u ht]
    simpa only [norm_smul, Real.norm_eq_abs, hu, mul_one, abs_mul] using
      (mul_le_mul_of_nonneg_left hd (abs_nonneg ε) : |ε| * |1-2*t| ≤ |ε| * 1)

theorem actual_resting_solution_not_even_C1_minimum {u : E} (hu : ‖u‖ = 1)
    {r : ℝ} (hr : 0 < r) :
    ∃ γ : ℝ → E, ContDiff ℝ ∞ γ ∧ γ 0 = 0 ∧ γ 1 = 0 ∧
      actualHarmonicAction γ < actualHarmonicAction (actualRestingPath : ℝ → E) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ < r ∧ ‖derivWithin γ (Icc 0 1) t‖ < r := by
  let ε := r / 2
  have he : 0 < ε := half_pos hr
  have her : |ε| < r := by
    rw [abs_of_nonneg he.le]
    exact half_lt_self hr
  obtain ⟨hs,h₀,h₁⟩ := actual_polynomial_competitor_smooth_endpoints ε u
  refine ⟨polynomialCompetitor ε u,hs,h₀,h₁,?_,?_⟩
  · rw [actual_polynomial_competitor_action ε hu,actual_resting_action_zero]
    exact neg_neg_of_pos (div_pos (sq_pos_of_pos he) (by norm_num))
  · intro t ht
    obtain ⟨hp,hv⟩ := actual_polynomial_competitor_uniform_bound ε hu ht
    exact ⟨hp.trans_lt her,hv.trans_lt her⟩

#print axioms actual_polynomial_competitor_smooth_endpoints
#print axioms actual_polynomial_competitor_velocity
#print axioms actual_polynomial_competitor_action
#print axioms actual_polynomial_competitor_uniform_bound
#print axioms actual_resting_solution_not_even_C1_minimum

end CannasHarness.Smooth.Ch19LeastAction
