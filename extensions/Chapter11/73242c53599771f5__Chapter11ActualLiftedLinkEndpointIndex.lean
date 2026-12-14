import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An elementary exact integer-endpoint check for a genuine lifted
circle direction. Two continuous lifts with the same initial angle
cannot differ by a nonzero whole turn at the endpoint: a half-turn
between them would contradict equality of their actual phases. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
open Set

def actualRealLinkPhase (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

theorem actual_real_link_phase_sub (a b : ℝ) :
    actualRealLinkPhase (a-b) = actualRealLinkPhase a / actualRealLinkPhase b := by
  simp only [actualRealLinkPhase,Complex.ofReal_sub,sub_mul,Complex.exp_sub]

theorem actual_real_link_phase_ne_zero (a : ℝ) : actualRealLinkPhase a ≠ 0 :=
  Complex.exp_ne_zero _

theorem actual_real_link_phase_pi : actualRealLinkPhase Real.pi = -1 :=
  Complex.exp_pi_mul_I

theorem actual_real_link_phase_neg_pi : actualRealLinkPhase (-Real.pi) = -1 := by
  simpa only [actualRealLinkPhase,Complex.ofReal_neg,neg_mul] using Complex.exp_neg_pi_mul_I

def ActualRelativeLinkHasAngleIndex (Γ : ℝ → ℂ) (k : ℤ) : Prop :=
  ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 1) ∧ θ 0 = 0 ∧ θ 1 = (2*Real.pi) * k ∧
    ∀ t ∈ Icc (0 : ℝ) 1, actualRealLinkPhase (θ t) = Γ t

theorem actual_equal_relative_phase_lifts_have_unique_endpoint_integer
    (a b : ℝ → ℝ) (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1))
    (h₀ : a 0 = b 0) (m n : ℤ)
    (hm : a 1 = (2 * Real.pi) * m) (hn : b 1 = (2 * Real.pi) * n)
    (hPh : ∀ t ∈ Icc (0 : ℝ) 1, actualRealLinkPhase (a t) = actualRealLinkPhase (b t)) :
    m = n := by
  let d : ℝ → ℝ := fun t => a t - b t
  have hC : ContinuousOn d (Icc 0 1) := ha.sub hb
  have hd₀ : d 0 = 0 := sub_eq_zero.mpr h₀
  have hd₁ : d 1 = (2*Real.pi) * ((m : ℝ) - (n : ℝ)) := by
    change a 1 - b 1 = _
    rw [hm,hn]
    ring
  have hOne (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : actualRealLinkPhase (d t) = 1 := by
    change actualRealLinkPhase (a t - b t) = 1
    rw [actual_real_link_phase_sub,hPh t ht,div_self (actual_real_link_phase_ne_zero (b t))]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hmn | hnm
  · have hI : (m : ℝ) + 1 ≤ n := by exact_mod_cast (Int.add_one_le_iff.2 hmn)
    have hLe : d 1 ≤ -Real.pi := by
      rw [hd₁]
      calc
        (2 * Real.pi) * ((m : ℝ) - (n : ℝ)) ≤ (2 * Real.pi) * (-1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith [Real.pi_pos])
        _ ≤ -Real.pi := by linarith [Real.pi_pos]
    have hX : -Real.pi ∈ Icc (d 1) (d 0) := ⟨hLe,by rw [hd₀]; linarith [Real.pi_pos]⟩
    obtain ⟨t,ht,hDt⟩ := (intermediate_value_Icc' (zero_le_one' ℝ) hC) hX
    have hbad := hOne t ht
    rw [hDt,actual_real_link_phase_neg_pi] at hbad
    norm_num at hbad
  · have hI : (n : ℝ) + 1 ≤ m := by exact_mod_cast (Int.add_one_le_iff.2 hnm)
    have hLe : Real.pi ≤ d 1 := by
      rw [hd₁]
      calc
        Real.pi ≤ (2 * Real.pi) * 1 := by linarith [Real.pi_pos]
        _ ≤ (2 * Real.pi) * ((m : ℝ) - (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith [Real.pi_pos])
    have hX : Real.pi ∈ Icc (d 0) (d 1) := ⟨by rw [hd₀]; exact Real.pi_pos.le,hLe⟩
    obtain ⟨t,ht,hDt⟩ := (intermediate_value_Icc (zero_le_one' ℝ) hC) hX
    have hbad := hOne t ht
    rw [hDt,actual_real_link_phase_pi] at hbad
    norm_num at hbad

theorem actual_relative_link_angle_index_is_unique
    {Γ : ℝ → ℂ} {m n : ℤ}
    (hm : ActualRelativeLinkHasAngleIndex Γ m)
    (hn : ActualRelativeLinkHasAngleIndex Γ n) : m = n := by
  obtain ⟨a,ha,ha₀,ha₁,haP⟩ := hm
  obtain ⟨b,hb,hb₀,hb₁,hbP⟩ := hn
  exact actual_equal_relative_phase_lifts_have_unique_endpoint_integer a b ha hb
    (ha₀.trans hb₀.symm) m n ha₁ hb₁ (fun t ht => (haP t ht).trans (hbP t ht).symm)

#print axioms actual_real_link_phase_sub
#print axioms actual_equal_relative_phase_lifts_have_unique_endpoint_integer
#print axioms actual_relative_link_angle_index_is_unique

end CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
