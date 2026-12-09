import CannasHarness.CodexAIGCChapter27SignedPositiveSlice

open Set Metric

namespace CannasHarness.Chapter27SignedAllSlices

open Chapter27SignedPositiveSlice

variable {P N : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

theorem signedSlice_zero_isPathConnected (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IsPathConnected (signedSlice (P := P) (N := N) a b 0) := by
  have hstar : StarConvex ℝ (0 : P × N) (signedSlice a b 0) := by
    intro z hz s t hs ht hst
    rw [smul_zero, zero_add]
    change ‖z.1‖ < a ∧ ‖z.2‖ < b ∧ ‖z.1‖ ^ 2 - ‖z.2‖ ^ 2 = 0 at hz
    change ‖t • z.1‖ < a ∧ ‖t • z.2‖ < b ∧ ‖t • z.1‖ ^ 2 - ‖t • z.2‖ ^ 2 = 0
    refine ⟨?_, ?_, ?_⟩
    · have h := convex_ball (0 : P) a (mem_ball_self ha)
        ((by simpa only [mem_ball, dist_zero_right] using hz.1) : z.1 ∈ ball 0 a) hs ht hst
      simpa only [smul_zero, zero_add, mem_ball, dist_zero_right] using h
    · have h := convex_ball (0 : N) b (mem_ball_self hb)
        ((by simpa only [mem_ball, dist_zero_right] using hz.2.1) : z.2 ∈ ball 0 b) hs ht hst
      simpa only [smul_zero, zero_add, mem_ball, dist_zero_right] using h
    · rw [norm_smul, norm_smul, mul_pow, mul_pow, sub_eq_zero.mp hz.2.2, sub_self]
  apply hstar.isPathConnected
  change ‖(0 : P)‖ < a ∧ ‖(0 : N)‖ < b ∧ ‖(0 : P)‖ ^ 2 - ‖(0 : N)‖ ^ 2 = 0
  simp [ha,hb]

private theorem positive_nonempty (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hP : (∀ x : P, x = 0) ∨ 1 < Module.rank ℝ P)
    (hne : (signedSlice (P := P) (N := N) a b c).Nonempty) :
    IsPathConnected (signedSlice (P := P) (N := N) a b c) := by
  obtain ⟨⟨x,y⟩, he⟩ := hne
  change ‖x‖ < a ∧ ‖y‖ < b ∧ ‖x‖ ^ 2 - ‖y‖ ^ 2 = c at he
  have ha' := (sq_lt_sq₀ (norm_nonneg x) ha.le).2 he.1
  have hac : c < a ^ 2 := by nlinarith [he.2.2, sq_nonneg ‖y‖]
  rcases hP with hP | hP
  · rw [hP x, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)] at he
    nlinarith [he.2.2, sq_nonneg ‖y‖]
  · exact signedSlice_pos_isPathConnected a b c ha hb hc hac hP

/-- All supported heights have connected slices if either signed factor is zero
or it has real dimension at least two. The slice is path connected, not merely connected. -/
theorem signedSlice_isPathConnected_of_nonempty (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hP : (∀ x : P, x = 0) ∨ 1 < Module.rank ℝ P)
    (hN : (∀ x : N, x = 0) ∨ 1 < Module.rank ℝ N)
    (hne : (signedSlice (P := P) (N := N) a b c).Nonempty) :
    IsPathConnected (signedSlice (P := P) (N := N) a b c) := by
  rcases lt_trichotomy c 0 with hneg | heq | hposc
  · let T : Set (N × P) := signedSlice b a (-c)
    have hImage : Prod.swap '' T = signedSlice (P := P) (N := N) a b c := by
      ext z
      constructor
      · rintro ⟨⟨y,x⟩,hy,rfl⟩
        refine ⟨hy.2.1,hy.1,?_⟩
        change ‖x‖ ^ 2 - ‖y‖ ^ 2 = c
        have hh : ‖y‖ ^ 2 - ‖x‖ ^ 2 = -c := hy.2.2
        linarith
      · intro hz
        refine ⟨z.swap,⟨hz.2.1,hz.1,?_⟩, by simp⟩
        change ‖z.2‖ ^ 2 - ‖z.1‖ ^ 2 = -c
        have hh : ‖z.1‖ ^ 2 - ‖z.2‖ ^ 2 = c := hz.2.2
        linarith
    have hT : T.Nonempty := by
      obtain ⟨z,hz⟩ := hne
      have hh : z ∈ Prod.swap '' T := hImage.symm ▸ hz
      obtain ⟨w,hw,_⟩ := hh
      exact ⟨w,hw⟩
    rw [← hImage]
    exact (positive_nonempty b a (-c) hb ha (neg_pos.mpr hneg) hN hT).image (continuous_snd.prodMk continuous_fst)
  · rw [heq]
    exact signedSlice_zero_isPathConnected a b ha hb
  · exact positive_nonempty a b c ha hb hposc hP hne

end CannasHarness.Chapter27SignedAllSlices
