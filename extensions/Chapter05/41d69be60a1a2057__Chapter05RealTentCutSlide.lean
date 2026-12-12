import CannasHarness.Chapter05BrownPrefixModificationConsequences

/-! Explicit one-dimensional cut slide, with a jointly continuous
formula for both directions when the new cut changes. It sends c to d,
has positive slopes inside the two subintervals, and is exactly the
identity outside [l,r]. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05RealTentCutSlide
open Set Function Topology

def cutTent (l c r x : ℝ) : ℝ :=
  max 0 (min ((x - l) / (c - l)) ((r - x) / (r - c)))

def cutSlide (l c r d x : ℝ) : ℝ :=
  x + (d - c) * cutTent l c r x

private theorem cutTent_eq_zero_left {l c r x : ℝ} (hc : l < c) (hx : x ≤ l) :
    cutTent l c r x = 0 :=
  max_eq_left ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hx) (sub_nonneg.mpr hc.le)))

private theorem cutTent_eq_zero_right {l c r x : ℝ} (hc : c < r) (hx : r ≤ x) :
    cutTent l c r x = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hx) (sub_nonneg.mpr hc.le)))

theorem cutSlide_fixed_left {l c r d x : ℝ} (hc : l < c) (hx : x ≤ l) :
    cutSlide l c r d x = x := by rw [cutSlide, cutTent_eq_zero_left hc hx, mul_zero, add_zero]

theorem cutSlide_fixed_right {l c r d x : ℝ} (hc : c < r) (hx : r ≤ x) :
    cutSlide l c r d x = x := by rw [cutSlide, cutTent_eq_zero_right hc hx, mul_zero, add_zero]

private theorem cutSlope_left_le_right {l c r x : ℝ} (hl : l < c) (hr : c < r) :
    (x - l) / (c - l) ≤ (r - x) / (r - c) ↔ x ≤ c := by
  rw [div_le_div_iff₀ (sub_pos.mpr hl) (sub_pos.mpr hr)]
  have hh : (r - x) * (c - l) - (x - l) * (r - c) = (c - x) * (r - l) := by ring
  rw [← sub_nonneg, hh, mul_nonneg_iff_of_pos_right (sub_pos.mpr (hl.trans hr)), sub_nonneg]

private theorem cutTent_left {l c r x : ℝ} (hl : l < c) (hr : c < r) (hlx : l ≤ x)
    (hxc : x ≤ c) : cutTent l c r x = (x - l) / (c - l) := by
  rw [cutTent, min_eq_left ((cutSlope_left_le_right hl hr).mpr hxc),
    max_eq_right (div_nonneg (sub_nonneg.mpr hlx) (sub_nonneg.mpr hl.le))]

private theorem cutTent_right {l c r x : ℝ} (hl : l < c) (hr : c < r) (hcx : c ≤ x)
    (hxr : x ≤ r) : cutTent l c r x = (r - x) / (r - c) := by
  by_cases hc : x = c
  · subst x
    rw [cutTent_left hl hr hl.le le_rfl, div_self (sub_ne_zero.mpr hl.ne'),
      div_self (sub_ne_zero.mpr hr.ne')]
  · have ht := lt_of_le_of_ne hcx (Ne.symm hc)
    rw [cutTent, min_eq_right (le_of_lt (lt_of_not_ge (fun h => (not_le_of_gt ht)
      ((cutSlope_left_le_right hl hr).mp h)))),
      max_eq_right (div_nonneg (sub_nonneg.mpr hxr) (sub_nonneg.mpr hr.le))]

theorem cutSlide_left {l c r d x : ℝ} (hl : l < c) (hr : c < r) (hlx : l ≤ x) (hxc : x ≤ c) :
    cutSlide l c r d x = l + (d - l) / (c - l) * (x - l) := by
  rw [cutSlide, cutTent_left hl hr hlx hxc]
  field_simp [(sub_pos.mpr hl).ne']; ring

theorem cutSlide_right {l c r d x : ℝ} (hl : l < c) (hr : c < r) (hcx : c ≤ x) (hxr : x ≤ r) :
    cutSlide l c r d x = r - (r - d) / (r - c) * (r - x) := by
  rw [cutSlide, cutTent_right hl hr hcx hxr]
  field_simp [(sub_pos.mpr hr).ne']; ring

theorem cutSlide_moves_cut {l c r d : ℝ} (hl : l < c) (hr : c < r) : cutSlide l c r d c = d := by
  rw [cutSlide, cutTent_left hl hr hl.le le_rfl, div_self (sub_pos.mpr hl).ne', mul_one]
  ring

theorem cutSlide_self (l c r x : ℝ) : cutSlide l c r c x = x := by
  rw [cutSlide, sub_self, zero_mul, add_zero]

private theorem cutSlide_left_mem {l c r d x : ℝ}
    (hc : c ∈ Ioo l r) (hd : d ∈ Ioo l r) (hx : x ∈ Icc l c) :
    cutSlide l c r d x ∈ Icc l d := by
  rw [cutSlide_left hc.1 hc.2 hx.1 hx.2]
  have hpos : 0 ≤ (d - l) / (c - l) := div_nonneg (sub_nonneg.mpr hd.1.le) (sub_nonneg.mpr hc.1.le)
  have hprod : (d - l) / (c - l) * (c - l) = d - l := div_mul_cancel₀ _ (sub_pos.mpr hc.1).ne'
  exact ⟨by linarith [mul_nonneg hpos (sub_nonneg.mpr hx.1)],
    by linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 l) hpos]⟩

private theorem cutSlide_right_mem {l c r d x : ℝ}
    (hc : c ∈ Ioo l r) (hd : d ∈ Ioo l r) (hx : x ∈ Icc c r) :
    cutSlide l c r d x ∈ Icc d r := by
  rw [cutSlide_right hc.1 hc.2 hx.1 hx.2]
  have hpos : 0 ≤ (r - d) / (r - c) := div_nonneg (sub_nonneg.mpr hd.2.le) (sub_nonneg.mpr hc.2.le)
  have hprod : (r - d) / (r - c) * (r - c) = r - d := div_mul_cancel₀ _ (sub_pos.mpr hc.2).ne'
  exact ⟨by linarith [mul_le_mul_of_nonneg_left (sub_le_sub_left hx.1 r) hpos],
    by linarith [mul_nonneg hpos (sub_nonneg.mpr hx.2)]⟩

theorem cutSlide_inverse {l c r d : ℝ} (hc : c ∈ Ioo l r) (hd : d ∈ Ioo l r) (x : ℝ) :
    cutSlide l d r c (cutSlide l c r d x) = x := by
  by_cases hL : x ≤ l
  · rw [cutSlide_fixed_left hc.1 hL, cutSlide_fixed_left hd.1 hL]
  by_cases hR : r ≤ x
  · rw [cutSlide_fixed_right hc.2 hR, cutSlide_fixed_right hd.2 hR]
  by_cases hx : x ≤ c
  · have hm := cutSlide_left_mem hc hd ⟨(lt_of_not_ge hL).le,hx⟩
    rw [cutSlide_left hd.1 hd.2 hm.1 hm.2, cutSlide_left hc.1 hc.2 (lt_of_not_ge hL).le hx]
    field_simp [(sub_pos.mpr hc.1).ne', (sub_pos.mpr hd.1).ne']; ring
  · have hm := cutSlide_right_mem hc hd ⟨(lt_of_not_ge hx).le,(lt_of_not_ge hR).le⟩
    rw [cutSlide_right hd.1 hd.2 hm.1 hm.2,
      cutSlide_right hc.1 hc.2 (lt_of_not_ge hx).le (lt_of_not_ge hR).le]
    field_simp [(sub_pos.mpr hc.2).ne', (sub_pos.mpr hd.2).ne']; ring

theorem continuous_cutSlide_family {X : Type*} [TopologicalSpace X] (l r : ℝ)
    {c d x : X → ℝ} (hc : Continuous c) (hd : Continuous d) (hx : Continuous x)
    (hci : ∀ q, c q ∈ Ioo l r) : Continuous (fun q => cutSlide l (c q) r (d q) (x q)) := by
  unfold cutSlide cutTent
  exact hx.add ((hd.sub hc).mul (continuous_const.max
    (((hx.sub continuous_const).div (hc.sub continuous_const) (fun q => (sub_pos.mpr (hci q).1).ne')).min
      ((continuous_const.sub hx).div (continuous_const.sub hc) (fun q => (sub_pos.mpr (hci q).2).ne')))))

def cutSlideHomeomorph {l c r d : ℝ} (hc : c ∈ Ioo l r) (hd : d ∈ Ioo l r) : ℝ ≃ₜ ℝ where
  toFun := cutSlide l c r d
  invFun := cutSlide l d r c
  left_inv := cutSlide_inverse hc hd
  right_inv := cutSlide_inverse hd hc
  continuous_toFun := continuous_cutSlide_family l r continuous_const continuous_const continuous_id (fun _ => hc)
  continuous_invFun := continuous_cutSlide_family l r continuous_const continuous_const continuous_id (fun _ => hd)

theorem cutSlide_strictMono {l c r d : ℝ} (hc : c ∈ Ioo l r) (hd : d ∈ Ioo l r) :
    StrictMono (cutSlide l c r d) := by
  intro x y hxy
  let f := cutSlideHomeomorph hc hd
  let a := min x l
  let b := max y r
  have hx : x ∈ Icc a b := ⟨min_le_left _ _, hxy.le.trans (le_max_left _ _)⟩
  have hy : y ∈ Icc a b := ⟨(min_le_left _ _).trans hxy.le,le_max_left _ _⟩
  have hab : a < b := hx.1.trans_lt (hxy.trans_le hy.2)
  have ha : f a = a := cutSlide_fixed_left hc.1 (min_le_right _ _)
  have hb : f b = b := cutSlide_fixed_right hc.2 (le_max_right _ _)
  apply (ContinuousOn.strictMonoOn_of_injOn_Icc hab.le (by rw [ha,hb]; exact hab.le) f.continuous.continuousOn
    f.injective.injOn) hx hy hxy

theorem cutSlide_image_Icc {l c r d a b : ℝ} (hc : c ∈ Ioo l r) (hd : d ∈ Ioo l r) :
    cutSlide l c r d '' Icc a b = Icc (cutSlide l c r d a) (cutSlide l c r d b) := by
  let f : ℝ ≃ₜ ℝ := cutSlideHomeomorph hc hd
  let h : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective f (cutSlide_strictMono hc hd) f.surjective
  exact h.image_Icc a b

#print axioms cutSlide_moves_cut
#print axioms cutSlide_inverse
#print axioms continuous_cutSlide_family
#print axioms cutSlide_strictMono
#print axioms cutSlide_image_Icc
end CannasHarness.Ch05RealTentCutSlide
