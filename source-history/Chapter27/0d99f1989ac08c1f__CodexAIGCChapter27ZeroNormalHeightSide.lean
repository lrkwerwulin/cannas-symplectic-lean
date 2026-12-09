import CannasHarness.CodexAIGCChapter27CriticalChartSection
import CannasHarness.CodexAIGCChapter27SectionImpliesSideGerm

set_option autoImplicit false
set_option warningAsError true
open Set TopologicalSpace
open CannasHarness.Smooth.Ch27CriticalHeight

namespace CannasHarness.Smooth.Ch27QuadraticSlice

variable {E F P X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [TopologicalSpace X]

/-- At a zero normal point the signed side from the actual chart domain
is intrinsically present; no additional basis of small critical charts is assumed. -/
theorem CriticalChart.sidePresent_at_zeroNormal
    {h : X → ℝ} {U : Opens X} {rp rm c : ℝ}
    (A : CriticalChart (E := E) (F := F) (P := P) h U rp rm c)
    (x : (U : Set X)) (hx : (A.coord x).2.val = 0)
    (hrp : 0 < rp) (hrm : 0 < rm) (right : Bool)
    (hrank : if right then 1 < Module.rank ℝ E else 1 < Module.rank ℝ F) :
    SidePresent h x.val right := by
  have hc : h x.val = c := by rw [A.height_eq x,hx]; simp [quadraticHeight]
  let D := modelHeightDomain (E := E) (F := F) rp rm
  let z : D := ⟨0,Or.inl rfl⟩
  obtain ⟨s,hs,hsec,hcoord⟩ := A.exists_continuous_section (A.coord x).1 hrp hrm
  have hbase : s z = x := by
    apply A.coord.injective
    obtain ⟨h₁,h₂⟩ := hcoord z rfl
    exact Prod.ext h₁ (Subtype.ext (h₂.trans hx.symm))
  let h' (y : X) := h y - c
  let f : D → X := fun u ↦ (s u).val
  have h'f (u : D) : h' (f u) = u.val := by
    change h (s u).val - c = u.val
    rw [hsec u]
    ring
  have h'x : h' x.val = 0 := sub_eq_zero.mpr hc
  let a := if right then rp^2 else rm^2
  have ha : 0 < a := by
    cases right
    · exact pow_pos hrm _
    · exact pow_pos hrp _
  have hD : signedBand (h' x.val) a right ⊆ D := by
    rw [h'x]
    intro t ht
    cases right
    · change 0-(rm^2) < t ∧ t < 0 at ht
      exact Or.inr (Or.inr ⟨hrank,by simpa only [zero_sub] using ht.1,ht.2⟩)
    · change 0 < t ∧ t < 0+rp^2 at ht
      exact Or.inr (Or.inl ⟨hrank,ht.1,by simpa only [zero_add] using ht.2⟩)
  have hp := sidePresent_of_continuous_section z h'x.symm f (continuous_subtype_val.comp hs)
    (congrArg Subtype.val hbase) h'f right ha hD
  intro V hV hxV
  obtain ⟨δ,hδ,hband⟩ := hp V hV hxV
  refine ⟨δ,hδ,?_⟩
  intro t ht
  have ht' : t - c ∈ signedBand (h' x.val) δ right := by
    rw [h'x]
    cases right
    · change h x.val - δ < t ∧ t < h x.val at ht
      change 0-δ < t-c ∧ t-c < 0
      constructor <;> linarith only [hc,ht.1,ht.2]
    · change h x.val < t ∧ t < h x.val + δ at ht
      change 0 < t-c ∧ t-c < 0+δ
      constructor <;> linarith only [hc,ht.1,ht.2]
  obtain ⟨y,hy,hy'⟩ := hband ht'
  refine ⟨y,hy,?_⟩
  change h y - c = t - c at hy'
  linarith only [hy']

end CannasHarness.Smooth.Ch27QuadraticSlice
