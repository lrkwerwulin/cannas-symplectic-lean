import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Real.Sqrt

open Set Metric

namespace CannasHarness.Chapter27SignedHeightInterval

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Available positive and negative directions decide which endpoints are
open. A missing sign puts the corresponding endpoint at zero, included. -/
def signedHeightInterval (pos neg : Prop) (r : ℝ) : Set ℝ := by
  classical
  exact { t | (if neg then -(r^2) < t else 0 ≤ t) ∧ (if pos then t < r^2 else t ≤ 0) }

variable {K P N : Type*}
    [NormedAddCommGroup K]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- The offset function in centered product coordinates. -/
def signedHeight (z : K × (P × N)) : ℝ := ‖z.2.1‖ ^ 2 - ‖z.2.2‖ ^ 2

private theorem eq_zero_of_not_nontrivial {V : Type*} [Zero V] (h : ¬ Nontrivial V) (v : V) :
    v = 0 := by
  rcases subsingleton_or_nontrivial V with hv | hv
  · exact hv.elim v 0
  · exact (h hv).elim

private def unitOrZero (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : V := by
  classical
  exact if h : Nontrivial V then
    haveI := h
    (exists_norm_eq V (c := 1) (by norm_num)).choose
    else 0

private theorem norm_unitOrZero (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ‖unitOrZero V‖ = if Nontrivial V then (1 : ℝ) else 0 := by
  classical
  by_cases h : Nontrivial V
  · haveI := h
    simp only [unitOrZero, dif_pos h, if_pos h]
    exact (exists_norm_eq V (c := 1) (by norm_num)).choose_spec
  · simp [unitOrZero, h]

private theorem ray_sq (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (t : ℝ) :
    ‖Real.sqrt t • unitOrZero V‖ ^ 2 = if Nontrivial V then max t 0 else 0 := by
  classical
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_unitOrZero]
  by_cases hv : Nontrivial V <;> simp only [hv, if_true, if_false, mul_one, mul_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  by_cases ht : 0 ≤ t
  · rw [max_eq_left ht, Real.sq_sqrt ht]
  · rw [max_eq_right (le_of_not_ge ht), Real.sqrt_eq_zero_of_nonpos (le_of_not_ge ht)]
    norm_num

/-- The actual max-norm product ball has the exact four-case signed height
range and has a continuous height section through its center. -/
theorem signedHeight_image_ball_and_section (r : ℝ) (hr : 0 < r) :
    signedHeight '' ball (0 : K × (P × N)) r =
      signedHeightInterval (Nontrivial P) (Nontrivial N) r ∧
    ∃ s : ℝ → K × (P × N), Continuous s ∧ s 0 = 0 ∧
      ∀ t ∈ signedHeightInterval (Nontrivial P) (Nontrivial N) r,
        s t ∈ ball 0 r ∧ signedHeight (s t) = t := by
  classical
  let s : ℝ → K × (P × N) := fun t =>
    (0, (Real.sqrt t • unitOrZero P, Real.sqrt (-t) • unitOrZero N))
  have hscont : Continuous s :=
    continuous_const.prodMk ((Real.continuous_sqrt.smul continuous_const).prodMk
      ((Real.continuous_sqrt.comp continuous_neg).smul continuous_const))
  have hs0 : s 0 = 0 := by simp [s]
  have hb (z : K × (P × N)) :
      z ∈ ball (0 : K × (P × N)) r ↔ ‖z.1‖ < r ∧ ‖z.2.1‖ < r ∧ ‖z.2.2‖ < r := by
    simp only [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
  have hs (t : ℝ) (ht : t ∈ signedHeightInterval (Nontrivial P) (Nontrivial N) r) :
      s t ∈ ball 0 r ∧ signedHeight (s t) = t := by
    change (if Nontrivial N then -(r^2) < t else 0 ≤ t) ∧
      (if Nontrivial P then t < r^2 else t ≤ 0) at ht
    have hP : (if Nontrivial P then max t 0 else 0) = max t 0 := by
      by_cases h : Nontrivial P
      · simp [h]
      · simpa [h] using (max_eq_right (by simpa only [if_neg h] using ht.2 : t ≤ 0)).symm
    have hN : (if Nontrivial N then max (-t) 0 else 0) = max (-t) 0 := by
      by_cases h : Nontrivial N
      · simp [h]
      · have ht' : 0 ≤ t := by simpa only [if_neg h] using ht.1
        simpa [h] using (max_eq_right (neg_nonpos.mpr ht')).symm
    have hP' : max t 0 < r^2 := by
      by_cases h : Nontrivial P
      · exact max_lt (by simpa only [if_pos h] using ht.2) (by positivity)
      · have ht' : t ≤ 0 := by simpa only [if_neg h] using ht.2
        rw [max_eq_right ht']
        positivity
    have hN' : max (-t) 0 < r^2 := by
      by_cases h : Nontrivial N
      · have ht' : -(r^2) < t := by simpa only [if_pos h] using ht.1
        exact max_lt (by linarith) (by positivity)
      · have ht' : 0 ≤ t := by simpa only [if_neg h] using ht.1
        rw [max_eq_right (neg_nonpos.mpr ht')]
        positivity
    have hp : ‖(s t).2.1‖ ^ 2 = max t 0 := (ray_sq P t).trans hP
    have hn : ‖(s t).2.2‖ ^ 2 = max (-t) 0 := (ray_sq N (-t)).trans hN
    refine ⟨(hb _).mpr ⟨by simpa [s] using hr, ?_, ?_⟩, ?_⟩
    · apply (sq_lt_sq₀ (norm_nonneg _) hr.le).mp
      simpa only [hp] using hP'
    · apply (sq_lt_sq₀ (norm_nonneg _) hr.le).mp
      simpa only [hn] using hN'
    · rw [signedHeight, hp, hn]
      by_cases h : 0 ≤ t
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · have ht' : t ≤ 0 := le_of_not_ge h
        rw [max_eq_right ht', max_eq_left (neg_nonneg.mpr ht')]
        ring
  refine ⟨?_, ⟨s, hscont, hs0, hs⟩⟩
  apply Subset.antisymm
  · rintro t ⟨z, hz, rfl⟩
    obtain ⟨_,hp,hn⟩ := (hb z).mp hz
    have hp' := (sq_lt_sq₀ (norm_nonneg _) hr.le).mpr hp
    have hn' := (sq_lt_sq₀ (norm_nonneg _) hr.le).mpr hn
    change (if Nontrivial N then -(r^2) < signedHeight z else 0 ≤ signedHeight z) ∧
      (if Nontrivial P then signedHeight z < r^2 else signedHeight z ≤ 0)
    constructor
    · by_cases h : Nontrivial N
      · rw [if_pos h, signedHeight]
        nlinarith [sq_nonneg ‖z.2.1‖]
      · rw [if_neg h, signedHeight, eq_zero_of_not_nontrivial h z.2.2]
        simp
    · by_cases h : Nontrivial P
      · rw [if_pos h, signedHeight]
        nlinarith [sq_nonneg ‖z.2.2‖]
      · rw [if_neg h, signedHeight, eq_zero_of_not_nontrivial h z.2.1]
        simp
  · intro t ht
    exact ⟨s t, (hs t ht).1, (hs t ht).2⟩

end

end CannasHarness.Chapter27SignedHeightInterval
