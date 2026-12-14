import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact

/-! The short simultaneous time test for genuine trajectories, using
an attained maximum and the signed interval mean-value estimate.
The proof does not use a supplied uniqueness theorem or an ODE import. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open Set Metric
open scoped NNReal Topology

namespace CannasHarness.Smooth.HW03ActualExactLiouville

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The same vector field on a Lipschitz region gives uniqueness on a
genuine two-sided short interval. Both forward and backward estimates
are obtained from the actual change of its two trajectories. -/
theorem bookModelODE_unique_on_short_interval
    (X : E → E) (u v : ℝ → E) (U : Set E) (K : ℝ≥0)
    (hK : LipschitzOnWith K X U) (a d : ℝ) (hd : 0 < d) (hsmall : (K : ℝ)*d < 1)
    (hu : MapsTo u (Icc (a-d) (a+d)) U) (hv : MapsTo v (Icc (a-d) (a+d)) U)
    (dU : ∀ t ∈ Icc (a-d) (a+d), HasDerivAt u (X (u t)) t)
    (dV : ∀ t ∈ Icc (a-d) (a+d), HasDerivAt v (X (v t)) t)
    (h0 : u a = v a) : EqOn u v (Icc (a-d) (a+d)) := by
  let J := Icc (a-d) (a+d)
  have ha : a ∈ J := ⟨by linarith,by linarith⟩
  have hcont : ContinuousOn (fun t => u t - v t) J :=
    fun t ht => ((dU t ht).continuousAt.sub (dV t ht).continuousAt).continuousWithinAt
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a,ha⟩ hcont.norm
  let P : ℝ := ‖u m - v m‖
  have hP (t : ℝ) (ht : t ∈ J) : ‖u t - v t‖ ≤ P := hmax ht
  have hB (t : ℝ) (ht : t ∈ J) : ‖X (u t) - X (v t)‖ ≤ (K : ℝ) * P := by
    have hk := hK.dist_le_mul (u t) (hu ht) (v t) (hv ht)
    rw [dist_eq_norm,dist_eq_norm] at hk
    exact hk.trans (mul_le_mul_of_nonneg_left (hP t ht) K.2)
  have hSeg (s t : ℝ) (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) :
      ‖(u t - v t) - (u s - v s)‖ ≤ (K : ℝ)*P*(t-s) := by
    have hsub : Icc s t ⊆ J := fun _ hb => ⟨hs.1.trans hb.1,hb.2.trans ht.2⟩
    exact norm_image_sub_le_of_norm_deriv_le_segment'
      (fun q hq => ((dU q (hsub hq)).sub (dV q (hsub hq))).hasDerivWithinAt)
      (fun q hq => hB q (hsub (Ico_subset_Icc_self hq))) t (right_mem_Icc.mpr hst)
  have hp0 : 0 ≤ P := norm_nonneg _
  have h0' : u a - v a = 0 := sub_eq_zero.mpr h0
  have hPsmall : P ≤ (K : ℝ)*P*d := by
    rcases le_total a m with ham | hma
    · simpa only [h0',sub_zero] using (hSeg a m ha hm ham).trans
        (mul_le_mul_of_nonneg_left (show m-a ≤ d from by linarith [hm.2])
          (mul_nonneg K.2 hp0))
    · simpa only [h0',zero_sub,norm_neg] using (hSeg m a hm ha hma).trans
        (mul_le_mul_of_nonneg_left (show a-m ≤ d from by linarith [hm.1])
          (mul_nonneg K.2 hp0))
  have hPzero : P = 0 := by
    by_contra hn
    have hpos : 0 < P := lt_of_le_of_ne hp0 (Ne.symm hn)
    have hh : (K : ℝ)*P*d < P := by
      calc
        (K : ℝ)*P*d = ((K : ℝ)*d)*P := mul_right_comm _ _ _
        _ < 1*P := mul_lt_mul_of_pos_right hsmall hpos
        _ = P := one_mul _
    exact (not_lt_of_ge hPsmall) hh
  intro t ht
  have H : ‖u t - v t‖ ≤ 0 := (hP t ht).trans_eq hPzero
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm H (norm_nonneg _)))

#print axioms bookModelODE_unique_on_short_interval
end CannasHarness.Smooth.HW03ActualExactLiouville
