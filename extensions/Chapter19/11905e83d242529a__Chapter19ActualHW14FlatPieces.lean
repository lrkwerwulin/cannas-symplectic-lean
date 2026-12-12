import CannasHarness.Chapter19ActualHW14ArcReparam
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Length-preserving smoothing of pieces before gluing. The two
endpoint collars are true open-time constant germs, not merely flat
jets or a smoothed path assumed to exist. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold Interval

namespace CannasHarness.Smooth.Ch19HW14

theorem exists_book_flat_clock {a b : ℝ} (hab : a < b) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ Monotone τ ∧ (∀ t, τ t ∈ Icc a b) ∧
      τ a = a ∧ τ b = b ∧ τ =ᶠ[𝓝 a] (fun _ => a) ∧ τ =ᶠ[𝓝 b] (fun _ => b) := by
  let T := b-a
  have hT : 0 < T := sub_pos.mpr hab
  let f := fun t : ℝ => 2*((t-a)/T)-(1/2:ℝ)
  let τ := fun t : ℝ => a+T*Real.smoothTransition (f t)
  have hmono : Monotone f := by
    intro x y hxy
    change 2*((x-a)/T)-(1/2:ℝ) ≤ 2*((y-a)/T)-(1/2:ℝ)
    gcongr
  have hs : ContDiff ℝ ∞ (Real.smoothTransition ∘ f) := Real.smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ f by dsimp only [f]; fun_prop)
  have hτ : ContDiff ℝ ∞ τ := by
    change ContDiff ℝ ∞ (fun t => a+T*(Real.smoothTransition ∘ f) t)
    fun_prop
  have hl {t : ℝ} (ht : t < a+T/4) : τ t = a := by
    have h : (t-a)/T ≤ 1/4 := (div_le_iff₀ hT).2 (by linarith)
    simp [τ, Real.smoothTransition.zero_of_nonpos (show f t ≤ 0 by dsimp only [f]; linarith [h])]
  have hr {t : ℝ} (ht : a+3*T/4 < t) : τ t = b := by
    have h : 3/4 ≤ (t-a)/T := (le_div_iff₀ hT).2 (by linarith)
    change a+T*Real.smoothTransition (f t) = b
    rw [Real.smoothTransition.one_of_one_le (show 1 ≤ f t by dsimp only [f]; linarith [h]),mul_one]
    dsimp only [T]
    ring
  refine ⟨τ,hτ,?_,?_,hl (by linarith),hr (by dsimp [T] at hT ⊢; linarith),?_,?_⟩
  · intro x y hxy
    simpa only [τ, add_comm a] using add_le_add_left (mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (hmono hxy)) hT.le) a
  · intro t
    have hh := Real.smoothTransition.nonneg (f t)
    have hh' := Real.smoothTransition.le_one (f t)
    have hleft : 0 ≤ T*Real.smoothTransition (f t) := mul_nonneg hT.le hh
    have hright : T*Real.smoothTransition (f t) ≤ T := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hh' hT.le
    change a ≤ a+T*Real.smoothTransition (f t) ∧ a+T*Real.smoothTransition (f t) ≤ b
    constructor
    · linarith
    · dsimp only [T] at hright ⊢
      linarith
  · filter_upwards [Iio_mem_nhds (show a < a+T/4 by linarith)] with t ht
    exact hl ht
  · filter_upwards [Ioi_mem_nhds (show a+3*T/4 < b by dsimp [T] at hT ⊢; linarith)] with t ht
    exact hr ht

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)

theorem exists_book_flattened_smooth_piece (G : SmoothRiemannianMetric E M)
    {a b : ℝ} (hab : a < b) {γ : ℝ → M} (hγ : ContMDiffOn IR IE ∞ γ (Icc a b)) :
    ∃ δ : ℝ → M, ContMDiff IR IE ∞ δ ∧ δ a = γ a ∧ δ b = γ b ∧
      δ =ᶠ[𝓝 a] (fun _ => γ a) ∧ δ =ᶠ[𝓝 b] (fun _ => γ b) ∧
      bookArcLength G δ a b = bookArcLength G γ a b := by
  obtain ⟨τ,hτ,hm,hmap,ha,hb,hEa,hEb⟩ := exists_book_flat_clock hab
  refine ⟨γ ∘ τ,hγ.comp_contMDiff hτ.contMDiff hmap,congrArg γ ha,congrArg γ hb,
    hEa.fun_comp γ,hEb.fun_comp γ,?_⟩
  exact homework14_arclength_increasing G hab hab hγ
    ((hτ.of_le (by simp)).contDiffOn) (hm.monotoneOn _) ha hb

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem bookArcLength_congrOn (G : SmoothRiemannianMetric E M) {a b : ℝ}
    (hab : a ≤ b) {γ δ : ℝ → M} (h : EqOn γ δ (Icc a b)) :
    bookArcLength G γ a b = bookArcLength G δ a b := by
  unfold bookArcLength
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro t ht
  simp only [bookSpeed,bookSpeedSquared,bookVelocity]
  rw [mfderivWithin_congr_of_mem h ht, h ht]

theorem bookArcLength_split_smooth (G : SmoothRiemannianMetric E M)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hac : a < c) {γ : ℝ → M}
    (hγ : ContMDiffOn IR IE ∞ γ (Icc a c)) :
    bookArcLength G γ a c = bookArcLength G γ a b + bookArcLength G γ b c := by
  have hC := bookSpeed_continuousOn G γ hac hγ
  have hA := (hC.mono (Icc_subset_Icc_right hbc)).intervalIntegrable_of_Icc (μ := volume) hab
  have hB := (hC.mono (Icc_subset_Icc_left hab)).intervalIntegrable_of_Icc (μ := volume) hbc
  unfold bookArcLength
  rw [← intervalIntegral.integral_add_adjacent_intervals hA hB]
  congr 1
  · apply intervalIntegral.integral_congr_Ioo_of_le hab
    intro t ht
    simp only [bookSpeed,bookSpeedSquared,bookVelocity,
      mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 (ht.2.trans_le hbc)),
      mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  · apply intervalIntegral.integral_congr_Ioo_of_le hbc
    intro t ht
    simp only [bookSpeed,bookSpeedSquared,bookVelocity,
      mfderivWithin_of_mem_nhds (Icc_mem_nhds (hab.trans_lt ht.1) ht.2),
      mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold IE ∞ M] in
theorem book_splice_two_flat_paths {b : ℝ} {γ δ : ℝ → M}
    (hγ : ContMDiff IR IE ∞ γ) (hδ : ContMDiff IR IE ∞ δ)
    (hγg : γ =ᶠ[𝓝 b] (fun _ => γ b)) (hδg : δ =ᶠ[𝓝 b] (fun _ => γ b)) :
    ContMDiff IR IE ∞ (fun t => if t ≤ b then γ t else δ t) := by
  intro t
  rcases lt_trichotomy t b with h|rfl|h
  · apply (hγ t).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with x hx
    exact if_pos hx.le
  · have hc : ContMDiffAt IR IE ∞ (fun _ : ℝ => γ t) t := contMDiffAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [hγg,hδg] with x hx hy
    by_cases hx' : x ≤ t
    · rw [if_pos hx',hx]
    · rw [if_neg hx',hy]
  · apply (hδ t).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact if_neg hx.not_ge

#print axioms exists_book_flat_clock
#print axioms exists_book_flattened_smooth_piece
#print axioms bookArcLength_split_smooth
#print axioms book_splice_two_flat_paths

end CannasHarness.Smooth.Ch19HW14
