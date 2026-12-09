import CannasHarness.CodexAIGCChapter27NonzeroNullSection
import CannasHarness.CodexAIGCChapter27SectionImpliesSideGerm

set_option autoImplicit false
set_option warningAsError true
open Set TopologicalSpace
open CannasHarness.Smooth.Ch27CriticalHeight

namespace CannasHarness.Smooth.Ch27QuadraticSlice

variable {E F P X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [TopologicalSpace P] [TopologicalSpace X]

/-- A two-sided local height section through a prescribed nonzero normal
point of the central level in an actual supplied ambient chart. -/
theorem CriticalChart.exists_section_nonzeroNull
    {h : X → ℝ} {U : Opens X} {rp rm c : ℝ}
    (A : CriticalChart (E := E) (F := F) (P := P) h U rp rm c)
    (x : (U : Set X)) (hx : h x.val = c) (hn : (A.coord x).2.val ≠ 0) (hrp : 0 < rp) :
    ∃ δ > 0, ∃ s : Ioo (c-δ) (c+δ) → X, Continuous s ∧
      (∀ t, h (s t) = t.val) ∧ ∀ t, t.val = c → s t = x.val := by
  let w := (A.coord x).2
  have hQ : quadraticHeight w.val = 0 := by
    have hh := A.height_eq x
    change h x.val = c + quadraticHeight w.val at hh
    linarith only [hh,hx]
  have hu : w.val.1 ≠ 0 := by
    intro hzero
    have hq : ‖w.val.1‖^2 - ‖w.val.2‖^2 = 0 := hQ
    rw [hzero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_sub,neg_eq_zero,pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0),norm_eq_zero] at hq
    exact hn (Prod.ext hzero hq)
  have hpow : 0 < ‖w.val.1‖^2 := pow_pos (norm_pos_iff.mpr hu) (2:ℕ)
  have hdiff : 0 < rp^2 - ‖w.val.1‖^2 := sub_pos.mpr
    (pow_lt_pow_left₀ w.property.1 (norm_nonneg _) (by decide : (2:ℕ) ≠ 0))
  let δ := min (‖w.val.1‖^2) (rp^2 - ‖w.val.1‖^2)
  have hδ : 0 < δ := lt_min hpow hdiff
  let D := Ioo (c-δ) (c+δ)
  let g (t : D) := nonzeroNullSection w.val.1 w.val.2 (t.val-c)
  have hshift : Continuous (fun t : D ↦ t.val-c) := by
    rw [show (fun t : D ↦ t.val-c) = (fun t : D ↦ t.val + -c) by funext t; rw [sub_eq_add_neg]]
    exact (continuous_add : Continuous (fun y : ℝ × ℝ ↦ y.1 + y.2)).comp
      (continuous_subtype_val.prodMk continuous_const)
  have hg : Continuous g := (continuous_nonzeroNullSection w.val.1 w.val.2).comp hshift
  have hmem (t : D) : g t ∈ boxSlice rp rm (t.val-c) := by
    apply nonzeroNullSection_mem hu w.property.2 hQ _ _ hrp
    · have hh := min_le_left (‖w.val.1‖^2) (rp^2 - ‖w.val.1‖^2)
      linarith only [hh,t.property.1]
    · have hh := min_le_right (‖w.val.1‖^2) (rp^2 - ‖w.val.1‖^2)
      linarith only [hh,t.property.2]
  let lift : D → normalBox (E := E) (F := F) rp rm := fun t ↦
    ⟨g t,boxSlice_subset_normalBox rp rm _ (hmem t)⟩
  have hl : Continuous lift := hg.subtype_mk _
  let s (t : D) := (A.coord.symm ((A.coord x).1,lift t)).val
  have hs : Continuous s := continuous_subtype_val.comp
    (A.coord.symm.continuous.comp (continuous_const.prodMk hl))
  refine ⟨δ,hδ,s,hs,?_,?_⟩
  · intro t
    change h (A.coord.symm ((A.coord x).1,lift t)).val = t.val
    rw [A.height_eq,A.coord.apply_symm_apply]
    have hgt : quadraticHeight (g t) = t.val-c := (hmem t).2.2
    change c + quadraticHeight (g t) = t.val
    linarith only [hgt]
  · intro t ht
    have hlt : lift t = w := by
      apply Subtype.ext
      change nonzeroNullSection w.val.1 w.val.2 (t.val-c) = w.val
      rw [ht,sub_self,nonzeroNullSection_zero hu,Prod.eta]
    change (A.coord.symm ((A.coord x).1,lift t)).val = x.val
    rw [hlt]
    exact congrArg Subtype.val (A.coord.symm_apply_apply x)

theorem CriticalChart.sidePresent_at_nonzeroNull
    {h : X → ℝ} {U : Opens X} {rp rm c : ℝ}
    (A : CriticalChart (E := E) (F := F) (P := P) h U rp rm c)
    (x : (U : Set X)) (hx : h x.val = c) (hn : (A.coord x).2.val ≠ 0) (hrp : 0 < rp)
    (right : Bool) : SidePresent h x.val right := by
  obtain ⟨δ,hδ,s,hs,hsec,hbase⟩ := A.exists_section_nonzeroNull x hx hn hrp
  let z : Ioo (c-δ) (c+δ) := ⟨c,by constructor <;> linarith only [hδ]⟩
  refine sidePresent_of_continuous_section z hx.symm s hs (hbase z rfl) hsec right hδ ?_
  rw [hx]
  intro t ht
  cases right
  · exact ⟨ht.1,lt_trans ht.2 (by linarith only [hδ])⟩
  · exact ⟨lt_trans (by linarith only [hδ]) ht.1,ht.2⟩

end CannasHarness.Smooth.Ch27QuadraticSlice
