import CannasHarness.CodexAIGCChapter27QuadraticSliceRanks

set_option autoImplicit false
set_option warningAsError true
open Set

namespace CannasHarness.Smooth.Ch27QuadraticSlice

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def modelHeightDomain (rp rm : ℝ) : Set ℝ :=
  {t | t = 0 ∨ (1 < Module.rank ℝ E ∧ 0 < t ∧ t < rp^2) ∨
    (1 < Module.rank ℝ F ∧ -(rm^2) < t ∧ t < 0)}

theorem boxSlice_heightDomain {rp rm t : ℝ} (hp : 0 < rp) (hm : 0 < rm)
    (he : Subsingleton E ∨ 1 < Module.rank ℝ E)
    (hf : Subsingleton F ∨ 1 < Module.rank ℝ F) :
    (boxSlice (E := E) (F := F) rp rm t).Nonempty ↔
      t ∈ modelHeightDomain (E := E) (F := F) rp rm := by
  change _ ↔ t = 0 ∨ (1 < Module.rank ℝ E ∧ 0 < t ∧ t < rp^2) ∨
    (1 < Module.rank ℝ F ∧ -(rm^2) < t ∧ t < 0)
  refine ⟨?_,?_⟩
  · intro hn
    obtain hlt | rfl | hgt := lt_trichotomy t 0
    · rcases hf with h | h
      · letI := h
        exact (Set.not_nonempty_empty (by simpa only [negativeSide_empty_of_subsingleton hlt] using hn)).elim
      · obtain ⟨p,hp₁,hp₂,hpt⟩ := hn
        have hq : ‖p.1‖^2 - ‖p.2‖^2 = t := hpt
        have hs := pow_lt_pow_left₀ hp₂ (norm_nonneg p.2) (by decide : 2 ≠ 0)
        exact Or.inr (Or.inr ⟨h,by linarith only [hq, hs, sq_nonneg ‖p.1‖],hlt⟩)
    · exact Or.inl rfl
    · rcases he with h | h
      · letI := h
        exact (Set.not_nonempty_empty (by simpa only [positiveSide_empty_of_subsingleton hgt] using hn)).elim
      · obtain ⟨p,hp₁,hp₂,hpt⟩ := hn
        have hq : ‖p.1‖^2 - ‖p.2‖^2 = t := hpt
        have hs := pow_lt_pow_left₀ hp₁ (norm_nonneg p.1) (by decide : 2 ≠ 0)
        exact Or.inr (Or.inl ⟨h,hgt,by linarith only [hq, hs, sq_nonneg ‖p.2‖]⟩)
  · rintro (rfl | ⟨h,ht,hp'⟩ | ⟨h,hm',ht⟩)
    · exact (zeroSlice_pathConnected hp hm).nonempty
    · exact (positiveSide_pathConnected_of_rank h ht hp hm hp').nonempty
    · exact (negativeSide_pathConnected_of_rank h ht hp hm hm').nonempty

theorem boxSlice_pathConnected_on_heightDomain {rp rm t : ℝ} (hp : 0 < rp) (hm : 0 < rm)
    (ht : t ∈ modelHeightDomain (E := E) (F := F) rp rm) :
    IsPathConnected (boxSlice (E := E) (F := F) rp rm t) := by
  rcases ht with rfl | ⟨h,ht,hp'⟩ | ⟨h,hm',ht⟩
  · exact zeroSlice_pathConnected hp hm
  · exact positiveSide_pathConnected_of_rank h ht hp hm hp'
  · exact negativeSide_pathConnected_of_rank h ht hp hm hm'

end CannasHarness.Smooth.Ch27QuadraticSlice
