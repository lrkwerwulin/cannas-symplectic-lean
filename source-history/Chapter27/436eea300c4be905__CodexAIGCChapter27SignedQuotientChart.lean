import CannasHarness.CodexAIGCChapter27OpenGroupSlabChart
import CannasHarness.CodexAIGCChapter27CriticalHeightGerm

set_option autoImplicit false
set_option warningAsError true
open Set TopologicalSpace
open scoped Function
open Classical

namespace CannasHarness.Smooth.Ch27CriticalHeight
open CannasHarness.Smooth.Ch27LevelComponentQuotient

variable {X ι : Type*} [TopologicalSpace X]

/-- The actual target of a signed quotient chart: at the central point
always, and on a given side exactly when that side is present. -/
def signedLocalSupport (a c b : ℝ) (left right : Prop) : Set ℝ :=
  Ioo a b ∩ {t | t = c ∨ (t < c ∧ left) ∨ (c < t ∧ right)}

theorem signedLocalSupport_cases {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (left right : Prop) [Decidable left] [Decidable right] :
    signedLocalSupport a c b left right =
      if left then (if right then Ioo a b else Ioc a c)
      else (if right then Ico c b else {c}) := by
  classical
  ext t
  by_cases hl : left <;> by_cases hr : right
  · simp only [hl, hr, if_true, signedLocalSupport, mem_inter_iff, mem_setOf_eq, and_true]
    exact ⟨And.left, fun ht ↦ ⟨ht, (lt_trichotomy t c).elim (fun h ↦ Or.inr (Or.inl h))
      (fun h ↦ h.elim Or.inl (fun h' ↦ Or.inr (Or.inr h')))⟩⟩
  · simp only [hl, hr, if_true, if_false, signedLocalSupport, mem_inter_iff, mem_setOf_eq,
      and_true, and_false, or_false, mem_Ioc]
    constructor
    · rintro ⟨h, ht⟩
      exact ⟨h.1, ht.elim le_of_eq le_of_lt⟩
    · intro h
      exact ⟨⟨h.1, h.2.trans_lt hcb⟩, (lt_or_eq_of_le h.2).elim Or.inr Or.inl⟩
  · simp only [hl, hr, if_true, if_false, signedLocalSupport, mem_inter_iff, mem_setOf_eq,
      and_true, and_false, false_or, mem_Ico]
    constructor
    · rintro ⟨h, ht⟩
      exact ⟨ht.elim (fun he ↦ he.symm.le) le_of_lt, h.2⟩
    · intro h
      exact ⟨⟨hac.trans_le h.1,h.2⟩, (lt_or_eq_of_le h.1).elim Or.inr (fun he ↦ Or.inl he.symm)⟩
  · simp only [hl, hr, if_false, signedLocalSupport, mem_inter_iff, mem_setOf_eq,
      and_false, or_false, mem_singleton_iff]
    exact ⟨And.right, fun he ↦ ⟨he.symm ▸ (show c ∈ Ioo a b from ⟨hac,hcb⟩),he⟩⟩

/-- The verified signed-band conclusion gives genuine open quotient
charts over the signed height supports, without continuous sections. -/
theorem signed_band_to_open_quotient_charts [CompactSpace X]
    (h : X → ℝ) (hh : Continuous h) (c : ℝ) (J : Set ℝ) (hJ : IsOpen J) (hc : c ∈ J)
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hd : Pairwise (Disjoint on U))
    (hcover : h ⁻¹' J ⊆ ⋃ i, U i)
    (hcomp : ∀ i t, t ∈ J → ∀ x ∈ U i ∩ h ⁻¹' {t},
      U i ∩ h ⁻¹' {t} = connectedComponentIn (h ⁻¹' {t}) x)
    (hcenter : ∀ i, (U i ∩ h ⁻¹' {c}).Nonempty)
    (support : ι → Bool → Prop)
    (hside : ∀ i right t, t ∈ J ∩ heightSide c right →
      ((U i ∩ h ⁻¹' {t}).Nonempty ↔ support i right)) :
    ∃ a b : ℝ, a < c ∧ c < b ∧ Icc a b ⊆ J ∧
      ∀ i, IsOpen (project h '' (U i ∩ h ⁻¹' Ioo a b)) ∧
        ∃ e : ↥(project h '' (U i ∩ h ⁻¹' Ioo a b)) ≃ₜ
          ↥(signedLocalSupport a c b (support i false) (support i true)),
          ∀ z, (e z : ℝ) = descendedHeight h (z : LevelQuotient h) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ c hc
  let a := c - ε / 2
  let b := c + ε / 2
  have ha : a < c := by dsimp [a]; linarith only [hε]
  have hb : c < b := by dsimp [b]; linarith only [hε]
  have hK : Icc a b ⊆ J := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    obtain ⟨h1,h2⟩ := ht
    dsimp [a,b] at h1 h2
    exact ⟨by linarith only [h1,hε], by linarith only [h2,hε]⟩
  have hsub : Ioo a b ⊆ Icc a b := fun _ ht ↦ ⟨ht.1.le, ht.2.le⟩
  refine ⟨a,b,ha,hb,hK,fun i ↦ ?_⟩
  obtain ⟨hop,e,he⟩ := exists_open_group_slab_height_chart h hh (Icc a b) (Ioo a b)
    isClosed_Icc isOpen_Ioo hsub U hU hd
    ((preimage_mono hK).trans hcover) i (fun t ht ↦ hcomp i t (hK ht))
  have hEq : h '' (U i ∩ h ⁻¹' Ioo a b) =
      signedLocalSupport a c b (support i false) (support i true) := by
    ext t
    have htI : t ∈ h '' (U i ∩ h ⁻¹' Ioo a b) ↔
        t ∈ Ioo a b ∧ (U i ∩ h ⁻¹' {t}).Nonempty := by
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx.2, x, hx.1, rfl⟩
      · rintro ⟨ht, x, hx⟩
        have eq : h x = t := hx.2
        have hxI : h x ∈ Ioo a b := eq.symm ▸ ht
        exact ⟨x, ⟨hx.1, hxI⟩, eq⟩
    rw [htI]
    change (_ ∧ _) ↔ t ∈ Ioo a b ∧
      (t = c ∨ (t < c ∧ support i false) ∨ (c < t ∧ support i true))
    refine and_congr_right fun ht ↦ ?_
    have htJ := hK (hsub ht)
    rcases lt_trichotomy t c with hlt | eq | hgt
    · simpa only [ne_of_lt hlt, hlt, not_lt_of_ge hlt.le, true_and, false_and, false_or, or_false]
        using hside i false t ⟨htJ,hlt⟩
    · subst t
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hcenter i⟩
    · simpa only [ne_of_gt hgt, hgt, not_lt_of_ge hgt.le, true_and, false_and, false_or, or_false]
        using hside i true t ⟨htJ,hgt⟩
  exact ⟨hop,e.trans (Homeomorph.setCongr hEq),he⟩

end CannasHarness.Smooth.Ch27CriticalHeight
