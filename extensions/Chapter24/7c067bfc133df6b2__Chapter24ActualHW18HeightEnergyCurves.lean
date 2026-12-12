import CannasHarness.Chapter24ActualHW18MeridianRoundEnergy
import Mathlib.Analysis.Convex.Deriv

/-! Exact two-branch diagram for every reduced height-energy level, and
strict convexity of the nonzero-angular-momentum effective potential. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Topology
open Set Function Filter
namespace CannasHarness.Smooth.Ch24HW18

def sphericalHeightPotentialSlope (j z : ℝ) : ℝ :=
  1 + j^2*z/(1-z^2)^2

private theorem actualHeightRadicand_hasDerivAt (z : ℝ) :
    HasDerivAt (fun x : ℝ => 1-x^2) (-2*z) z := by
  have h := (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_pow 2 z)
  have he : (0 : ℝ) - (2 : ℝ) * z^(2-1) = -2*z := by norm_num
  rw [← he]
  exact h

theorem sphericalEffectiveHeightPotential_derivative (j : ℝ) (t : AxialHeightDomain) :
    HasDerivAt (sphericalEffectiveHeightPotential j) (sphericalHeightPotentialSlope j t.val) t.val := by
  let z : ℝ := t.val
  have hd : 1-z^2 ≠ 0 := (axialRadicand_positive t).ne'
  have hb := (actualHeightRadicand_hasDerivAt z).const_mul (2 : ℝ)
  have h : HasDerivAt (sphericalEffectiveHeightPotential j)
      (((0 : ℝ)*(2*(1-z^2)) - j^2*(2*(-2*z))) / (2*(1-z^2))^2 + 1) z :=
    ((hasDerivAt_const z (j^2)).div hb (mul_ne_zero (by norm_num) hd)).add (hasDerivAt_id z)
  have he : ((0 : ℝ)*(2*(1-z^2)) - j^2*(2*(-2*z))) / (2*(1-z^2))^2 + 1 =
      sphericalHeightPotentialSlope j z := by
    unfold sphericalHeightPotentialSlope
    field_simp [hd]
    ring
  rw [he] at h
  exact h

theorem sphericalHeightPotentialSlope_derivative (j : ℝ) (t : AxialHeightDomain) :
    HasDerivAt (sphericalHeightPotentialSlope j)
      (j^2*(1+3*t.val^2)/(1-t.val^2)^3) t.val := by
  let z : ℝ := t.val
  have hd : 1-z^2 ≠ 0 := (axialRadicand_positive t).ne'
  have ha : HasDerivAt (fun x : ℝ => j^2*x) (j^2) z := hasDerivAt_const_mul (j^2)
  have hb := (actualHeightRadicand_hasDerivAt z).pow 2
  have h : HasDerivAt (sphericalHeightPotentialSlope j)
      ((0 : ℝ) + ((j^2*(1-z^2)^2 - (j^2*z)*(2*(1-z^2)^(2-1)*(-2*z))) / ((1-z^2)^2)^2)) z :=
    (hasDerivAt_const z (1 : ℝ)).add (ha.div hb (pow_ne_zero _ hd))
  have he : (0 : ℝ) + ((j^2*(1-z^2)^2 - (j^2*z)*(2*(1-z^2)^(2-1)*(-2*z))) / ((1-z^2)^2)^2) =
      j^2*(1+3*z^2)/(1-z^2)^3 := by
    field_simp [hd]
    ring
  rw [he] at h
  exact h

theorem sphericalEffectiveHeightPotential_strictConvex (j : ℝ) (hj : j ≠ 0) :
    StrictConvexOn ℝ (Ioo (-1) 1) (sphericalEffectiveHeightPotential j) := by
  have hDeriv (z : ℝ) (hz : z ∈ Ioo (-1:ℝ) 1) :
      deriv (deriv (sphericalEffectiveHeightPotential j)) z =
        j^2*(1+3*z^2)/(1-z^2)^3 := by
    have he : deriv (sphericalEffectiveHeightPotential j) =ᶠ[𝓝 z] sphericalHeightPotentialSlope j := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with x hx
      exact (sphericalEffectiveHeightPotential_derivative j ⟨x,hx⟩).deriv
    rw [Filter.EventuallyEq.deriv_eq he]
    exact (sphericalHeightPotentialSlope_derivative j ⟨z,hz⟩).deriv
  refine strictConvexOn_of_deriv2_pos' (convex_Ioo _ _) ?_ ?_
  · intro z hz
    exact (sphericalEffectiveHeightPotential_derivative j ⟨z,hz⟩).continuousAt.continuousWithinAt
  · intro z hz
    change 0 < deriv (deriv (sphericalEffectiveHeightPotential j)) z
    rw [hDeriv z hz]
    exact div_pos (mul_pos (sq_pos_of_ne_zero hj) (by nlinarith [sq_nonneg z]))
      (pow_pos (axialRadicand_positive ⟨z,hz⟩) _)

theorem sphericalReducedHeightEnergy_split (j z k : ℝ) :
    sphericalReducedHeightEnergy j z k =
      sphericalEffectiveHeightPotential j z + ((1-z^2)*k^2)/2 := by
  unfold sphericalReducedHeightEnergy sphericalEffectiveHeightPotential
  rw [div_mul_eq_div_div]
  ring

def sphericalHeightEnergyBranch (j h z : ℝ) : ℝ :=
  Real.sqrt (2*(h-sphericalEffectiveHeightPotential j z)/(1-z^2))

theorem sphericalReducedHeightLevel_two_graphs (j h k : ℝ) (t : AxialHeightDomain) :
    sphericalReducedHeightEnergy j t.val k = h ↔
      sphericalEffectiveHeightPotential j t.val ≤ h ∧
        (k = sphericalHeightEnergyBranch j h t.val ∨ k = -sphericalHeightEnergyBranch j h t.val) := by
  let z : ℝ := t.val
  let V := sphericalEffectiveHeightPotential j z
  let D := 1-z^2
  have hd : 0 < D := axialRadicand_positive t
  have hx : sphericalReducedHeightEnergy j z k = V+(D*k^2)/2 :=
    sphericalReducedHeightEnergy_split j z k
  change sphericalReducedHeightEnergy j z k = h ↔ V ≤ h ∧
    (k = Real.sqrt (2*(h-V)/D) ∨ k = -Real.sqrt (2*(h-V)/D))
  constructor
  · intro he
    have hv : V ≤ h := by rw [← he,hx]; linarith [mul_nonneg hd.le (sq_nonneg k)]
    have hm : 2*(h-V)/D = k^2 := (div_eq_iff hd.ne').2 (by linarith [he,hx])
    rw [hm,Real.sqrt_sq_eq_abs]
    refine ⟨hv,?_⟩
    by_cases hk : 0 ≤ k
    · exact Or.inl (abs_of_nonneg hk).symm
    · exact Or.inr (by rw [abs_of_neg (lt_of_not_ge hk),neg_neg])
  · rintro ⟨hv,hk | hk⟩
    all_goals
      have hq : 0 ≤ 2*(h-V)/D := div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 hv)) hd.le
      have hs : k^2 = 2*(h-V)/D := by rw [hk]; simp only [even_two.neg_pow,Real.sq_sqrt hq]
      rw [hx,hs]
      field_simp [hd.ne']
      ring

#print axioms sphericalEffectiveHeightPotential_derivative
#print axioms sphericalHeightPotentialSlope_derivative
#print axioms sphericalEffectiveHeightPotential_strictConvex
#print axioms sphericalReducedHeightLevel_two_graphs
end CannasHarness.Smooth.Ch24HW18
