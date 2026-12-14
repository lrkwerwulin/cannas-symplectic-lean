import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-! Bounded speeds *until a genuine first hit* and comparison of
already given real curves. No existence or uniqueness engine for
ODEs is used. The first-hit proof does not assume in advance that
the candidate stays inside the ball where the speed is bounded. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped Topology
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "I" => (Icc (0:ℝ) 1)

omit [NormedSpace ℝ X] in
private theorem marked_distance_triangle (x y c : X) :
    ‖x-c‖ ≤ ‖x-y‖ + ‖y-c‖ := by
  rw [← sub_add_sub_cancel x y c] at ⊢
  exact norm_add_le _ _

/-- A candidate with genuine derivative on the unit interval
cannot leave the radius-`r` ball. Only a speed bound up to its
first hit is used; the concluded margin is the exact smaller
radius `3*r/4` throughout the interval. -/
theorem marked_first_hit_closedBall_barrier {γ v : ℝ → X} {c : X} {r : ℝ} (hr : 0 < r)
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ (v t) I t)
    (hStart : ‖γ 0 - c‖ < r/2)
    (hSpeed : ∀ t ∈ I, γ t ∈ Metric.closedBall c r → ‖v t‖ ≤ r/4) :
    ∀ t ∈ I, ‖γ t-c‖ < 3*r/4 := by
  let f : ℝ → ℝ := fun t => ‖γ t-c‖
  have hCont : ContinuousOn γ I := fun t ht => (hγ t ht).continuousWithinAt
  have hCont' : ContinuousOn (fun t => γ t-c) I := hCont.sub continuousOn_const
  have hf0 := (continuous_norm (E := X)).comp_continuousOn hCont'
  have hf : ContinuousOn f I := hf0
  have hin0 : f 0 < r := lt_trans hStart (by linarith)
  have htime (t : ℝ) (ht : t ∈ I) : Icc (0:ℝ) t ⊆ I := Icc_subset_Icc (le_refl 0) ht.2
  let H : Set ℝ := I ∩ f ⁻¹' ({r} : Set ℝ)
  have hH : IsCompact H :=
    isCompact_Icc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left
  have hMeet (t : ℝ) (ht : t ∈ I) (hr' : r ≤ f t) : ∃ s ∈ Icc (0:ℝ) t, f s = r := by
    exact intermediate_value_Icc ht.1 (hf.mono (htime t ht)) ⟨hin0.le,hr'⟩
  have hShort (t : ℝ) (ht : t ∈ I) (hst : ∀ s ∈ Icc (0:ℝ) t, f s ≤ r) :
      ‖γ t-γ 0‖ ≤ r/4*t := by
    have hder (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) :
        HasDerivWithinAt γ (v s) (Icc (0:ℝ) t) s := (hγ s (htime t ht hs)).mono (htime t ht)
    have hb (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) : ‖v s‖ ≤ r/4 :=
      hSpeed s (htime t ht hs) (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hst s hs)
    have ha := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hb (convex_Icc (0:ℝ) t)
      (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1)
    simpa only [sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] using ha
  have hNoHit : ¬ H.Nonempty := by
    intro hn
    obtain ⟨u,hu,hmin⟩ := hH.exists_isMinOn hn continuousOn_id
    have huI : u ∈ I := hu.1
    have hur : f u = r := hu.2
    have hstay (s : ℝ) (hs : s ∈ Icc (0:ℝ) u) : f s ≤ r := by
      by_contra! hn'
      obtain ⟨w,hw,hwEq⟩ := hMeet s (htime u huI hs) hn'.le
      have hwH : w ∈ H := ⟨htime s (htime u huI hs) hw,hwEq⟩
      have hwlt : w < s := lt_of_le_of_ne hw.2 (fun he => (ne_of_gt hn') (he ▸ hwEq))
      have hge := (isMinOn_iff.mp hmin) w hwH
      exact (not_lt_of_ge hge) (hwlt.trans_le hs.2)
    have hd := hShort u huI hstay
    have hD : f u ≤ r/4*u + f 0 :=
      (marked_distance_triangle (γ u) (γ 0) c).trans (add_le_add hd le_rfl)
    have hMul : r/4*u ≤ r/4 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left huI.2 (by positivity : 0 ≤ r/4)
    have hf0' : f 0 < r/2 := hStart
    linarith
  have hall (t : ℝ) (ht : t ∈ I) : f t ≤ r := by
    by_contra! hb
    obtain ⟨s,hs,he⟩ := hMeet t ht hb.le
    exact hNoHit ⟨s,htime t ht hs,he⟩
  intro t ht
  have hd := hShort t ht (fun s hs => hall s (htime t ht hs))
  have hh : f t ≤ r/4*t + f 0 :=
    (marked_distance_triangle (γ t) (γ 0) c).trans (add_le_add hd le_rfl)
  have hm : r/4*t ≤ r/4 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ r/4)
  have h0 : f 0 < r/2 := hStart
  change f t < 3*r/4
  linarith

/-- Actual quantitative comparison of two supplied curves. The
estimate works with *any* comparison time s in the same unit
interval, so it also implies uniqueness from an equal endpoint.
It is not a statement that data at either endpoint have a solution. -/
theorem marked_unit_curve_two_time_comparison {γ η v w : ℝ → X}
    (hγ : ∀ t ∈ I, HasDerivWithinAt γ (v t) I t)
    (hη : ∀ t ∈ I, HasDerivWithinAt η (w t) I t)
    (hL : ∀ t ∈ I, ‖v t - w t‖ ≤ (1/4:ℝ)*‖γ t-η t‖) :
    ∀ s ∈ I, ∀ t ∈ I, ‖γ t-η t‖ ≤ (4/3:ℝ)*‖γ s-η s‖ := by
  let δ : ℝ → X := fun t => γ t-η t
  let f : ℝ → ℝ := fun t => ‖δ t‖
  have hDer (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt δ (v t-w t) I t :=
    (hγ t ht).sub (hη t ht)
  have hC : ContinuousOn δ I := fun t ht => (hDer t ht).continuousWithinAt
  have hC' := (continuous_norm (E := X)).comp_continuousOn hC
  have hf : ContinuousOn f I := hC'
  obtain ⟨u,hu,hmax⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMaxOn
    ⟨0,left_mem_Icc.2 zero_le_one⟩ hf
  let M := f u
  have hM : 0 ≤ M := norm_nonneg _
  have hMax (t : ℝ) (ht : t ∈ I) : f t ≤ M := (isMaxOn_iff.mp hmax) t ht
  have hV (t : ℝ) (ht : t ∈ I) : ‖v t-w t‖ ≤ (1/4:ℝ)*M :=
    (hL t ht).trans (mul_le_mul_of_nonneg_left (hMax t ht) (by norm_num))
  intro s hs t ht
  have hd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hDer hV
    (convex_Icc (0:ℝ) 1) hs hu
  have huu : ‖u-s‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨by linarith only [hu.1,hs.2],by linarith only [hu.2,hs.1]⟩
  have h₄ : ‖δ u-δ s‖ ≤ (1/4:ℝ)*M := hd.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left huu
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/4) hM))
  have hS : M ≤ ‖δ u-δ s‖ + f s := by
    change ‖δ u‖ ≤ ‖δ u-δ s‖ + ‖δ s‖
    simpa only [sub_zero] using marked_distance_triangle (δ u) (δ s) (0:X)
  have hM' : M ≤ (1/4:ℝ)*M + f s := hS.trans (add_le_add h₄ le_rfl)
  have hh : M ≤ (4/3:ℝ)*f s := by linarith
  exact (hMax t ht).trans hh

end Cannas.ActualCoisotropicAffine
