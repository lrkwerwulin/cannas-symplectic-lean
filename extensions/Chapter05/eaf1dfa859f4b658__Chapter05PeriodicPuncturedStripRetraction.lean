import CannasHarness.Chapter05PuncturedRectangleRadialRetraction
import Mathlib.Topology.Order.AtTopBotIxx

/-! The literal punctured strip, with one interior puncture per unit
cell, retracts onto the two horizontal edges and all integer translates
of its vertical seam. The closed cells are locally finite. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05PeriodicPuncturedStripRetraction
open Set Function Filter Topology unitInterval
open Ch05NativePlaneDisplacementAngle Ch05PuncturedRectangleRadialRetraction

structure PeriodicStripGeometry where
  seam : ℝ
  lower : ℝ
  upper : ℝ
  center : VectorPlane
  cx : center.1 ∈ Ioo seam (seam + 1)
  cy : center.2 ∈ Ioo lower upper

def liftedCenter (b : PeriodicStripGeometry) (k : ℤ) : VectorPlane :=
  (b.center.1 + (k : ℝ), b.center.2)

def stripDomain (b : PeriodicStripGeometry) : Set VectorPlane :=
  {p | p.2 ∈ Icc b.lower b.upper ∧ ∀ k : ℤ, p ≠ liftedCenter b k}

abbrev PuncturedStrip (b : PeriodicStripGeometry) := ↥(stripDomain b)

def ladder (b : PeriodicStripGeometry) : Set (PuncturedStrip b) :=
  {p | p.1.2 = b.lower ∨ p.1.2 = b.upper ∨ ∃ k : ℤ, p.1.1 = b.seam + (k : ℝ)}

private def extents (b : PeriodicStripGeometry) : RectangleExtents where
  left := b.center.1 - b.seam
  right := b.seam + 1 - b.center.1
  bottom := b.center.2 - b.lower
  top := b.upper - b.center.2
  left_pos := sub_pos.mpr b.cx.1
  right_pos := sub_pos.mpr b.cx.2
  bottom_pos := sub_pos.mpr b.cy.1
  top_pos := sub_pos.mpr b.cy.2

def tileInterval (b : PeriodicStripGeometry) (k : ℤ) : Set ℝ :=
  Icc (b.seam + (k : ℝ)) (b.seam + (k : ℝ) + 1)

theorem tileInterval_locallyFinite (b : PeriodicStripGeometry) : LocallyFinite (tileInterval b) := by
  have hL : Tendsto (fun k : ℤ => b.seam + (k : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro q
    apply eventually_atTop.2
    refine ⟨⌈q - b.seam⌉, fun k hk => ?_⟩
    have h₁ := Int.le_ceil (q - b.seam)
    have h₂ : (⌈q - b.seam⌉ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hR : Tendsto (fun k : ℤ => b.seam + (k : ℝ) + 1) atBot atBot := by
    apply tendsto_atBot.2
    intro q
    apply eventually_atBot.2
    refine ⟨⌊q - b.seam - 1⌋, fun k hk => ?_⟩
    have h₁ := Int.floor_le (q - b.seam - 1)
    have h₂ : (k : ℝ) ≤ (⌊q - b.seam - 1⌋ : ℝ) := by exact_mod_cast hk
    linarith
  exact locallyFinite_Icc_of_tendsto hL hR

private def tileIndex (b : PeriodicStripGeometry) (x : ℝ) : ℤ := ⌊x - b.seam⌋

private theorem tileIndex_mem (b : PeriodicStripGeometry) (x : ℝ) :
    x ∈ tileInterval b (tileIndex b x) := by
  change b.seam + (⌊x - b.seam⌋ : ℝ) ≤ x ∧ x ≤ b.seam + (⌊x - b.seam⌋ : ℝ) + 1
  exact ⟨by linarith [Int.floor_le (x - b.seam)], by linarith [Int.lt_floor_add_one (x - b.seam)]⟩

private def translatedFrom (b : PeriodicStripGeometry) (k : ℤ) (p : PuncturedStrip b) :
    PuncturedPlane := ⟨p.1 - liftedCenter b k, sub_ne_zero.mpr (p.2.2 k)⟩

private def movedFrom (b : PeriodicStripGeometry) (k : ℤ) (v : I × PuncturedStrip b) :=
  radialRectangleHomotopy (extents b) (v.1, translatedFrom b k v.2)

private def tileMove (b : PeriodicStripGeometry) (k : ℤ) (v : I × PuncturedStrip b) : VectorPlane :=
  liftedCenter b k + (movedFrom b k v).1

private theorem continuous_tileMove (b : PeriodicStripGeometry) (k : ℤ) :
    Continuous (tileMove b k) := by
  have hd : Continuous (translatedFrom b k) :=
    (continuous_subtype_val.sub continuous_const).subtype_mk _
  have hm : Continuous (movedFrom b k) :=
    (continuous_radialRectangleHomotopy (extents b)).comp
      (continuous_fst.prodMk (hd.comp continuous_snd))
  exact continuous_const.add (continuous_subtype_val.comp hm)

private theorem gauge_le_iff_in_cell (b : PeriodicStripGeometry) (k : ℤ) (p : PuncturedStrip b) :
    rectangleGauge (extents b) (translatedFrom b k p).1 ≤ 1 ↔ p.1.1 ∈ tileInterval b k := by
  rw [rectangleGauge_le_one]
  change (-(b.center.1 - b.seam) ≤ p.1.1 - (b.center.1 + (k : ℝ)) ∧
    p.1.1 - (b.center.1 + (k : ℝ)) ≤ b.seam + 1 - b.center.1) ∧
    (-(b.center.2 - b.lower) ≤ p.1.2 - b.center.2 ∧
    p.1.2 - b.center.2 ≤ b.upper - b.center.2) ↔
      b.seam + (k : ℝ) ≤ p.1.1 ∧ p.1.1 ≤ b.seam + (k : ℝ) + 1
  have hy₁ := p.2.1.1
  have hy₂ := p.2.1.2
  constructor
  · rintro ⟨⟨hl, hr⟩, _⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hr⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem tileMove_keeps_bounds (b : PeriodicStripGeometry) (k : ℤ)
    (v : I × PuncturedStrip b) (h : v.2.1.1 ∈ tileInterval b k) :
    (tileMove b k v).1 ∈ tileInterval b k ∧ (tileMove b k v).2 ∈ Icc b.lower b.upper := by
  have hg := radialRectangleHomotopy_stays_in_closed_rectangle (extents b)
    (v.1, translatedFrom b k v.2) ((gauge_le_iff_in_cell b k v.2).mpr h)
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := (rectangleGauge_le_one _ _).mp hg
  change -(b.center.1 - b.seam) ≤ (movedFrom b k v).1.1 at h₁
  change (movedFrom b k v).1.1 ≤ b.seam + 1 - b.center.1 at h₂
  change -(b.center.2 - b.lower) ≤ (movedFrom b k v).1.2 at h₃
  change (movedFrom b k v).1.2 ≤ b.upper - b.center.2 at h₄
  change (b.seam + (k : ℝ) ≤ b.center.1 + (k : ℝ) + (movedFrom b k v).1.1 ∧
    b.center.1 + (k : ℝ) + (movedFrom b k v).1.1 ≤ b.seam + (k : ℝ) + 1) ∧
    (b.lower ≤ b.center.2 + (movedFrom b k v).1.2 ∧ b.center.2 + (movedFrom b k v).1.2 ≤ b.upper)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem tileMove_fixed_vertical (b : PeriodicStripGeometry) (k : ℤ)
    (v : I × PuncturedStrip b) (h : v.2.1.1 ∈ tileInterval b k)
    (hv : v.2.1.1 = b.seam + (k : ℝ) ∨ v.2.1.1 = b.seam + (k : ℝ) + 1) :
    tileMove b k v = v.2.1 := by
  have h₀ := (gauge_le_iff_in_cell b k v.2).mpr h
  have h₁ := (rectangleGauge_le_one _ _).mp h₀
  have hg : rectangleGauge (extents b) (translatedFrom b k v.2).1 = 1 := by
    apply (rectangleGauge_one_iff_literal_boundary _ _).mpr
    refine ⟨h₁.1, h₁.2, ?_⟩
    rcases hv with (hv|hv)
    · left
      change v.2.1.1 - (b.center.1 + (k : ℝ)) = -(b.center.1 - b.seam)
      linarith
    · right; left
      change v.2.1.1 - (b.center.1 + (k : ℝ)) = b.seam + 1 - b.center.1
      linarith
  unfold tileMove movedFrom
  rw [radialRectangleHomotopy_fixed_boundary _ _ hg]
  change liftedCenter b k + (v.2.1 - liftedCenter b k) = v.2.1
  abel

private theorem neighbor_ends (b : PeriodicStripGeometry) {k j : ℤ} (hkj : k < j) {x : ℝ}
    (hk : x ∈ tileInterval b k) (hj : x ∈ tileInterval b j) :
    x = b.seam + (k : ℝ) + 1 ∧ x = b.seam + (j : ℝ) := by
  have hp : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show k + 1 ≤ j by omega)
  exact ⟨le_antisymm hk.2 (by linarith [hj.1]), le_antisymm (by linarith [hk.2]) hj.1⟩

private theorem tileMove_agree (b : PeriodicStripGeometry) {k j : ℤ}
    (v : I × PuncturedStrip b) (hk : v.2.1.1 ∈ tileInterval b k)
    (hj : v.2.1.1 ∈ tileInterval b j) : tileMove b k v = tileMove b j v := by
  rcases lt_trichotomy k j with (h|h|h)
  · have he := neighbor_ends b h hk hj
    exact (tileMove_fixed_vertical b k v hk (Or.inr he.1)).trans
      (tileMove_fixed_vertical b j v hj (Or.inl he.2)).symm
  · subst j; rfl
  · have he := neighbor_ends b h hj hk
    exact (tileMove_fixed_vertical b k v hk (Or.inl he.2)).trans
      (tileMove_fixed_vertical b j v hj (Or.inr he.1)).symm

private theorem tileMove_is_in_domain (b : PeriodicStripGeometry) (k : ℤ)
    (v : I × PuncturedStrip b) (hk : v.2.1.1 ∈ tileInterval b k) :
    tileMove b k v ∈ stripDomain b := by
  obtain ⟨hx, hy⟩ := tileMove_keeps_bounds b k v hk
  refine ⟨hy, ?_⟩
  intro j he
  have hm := b.cx
  have hs := congrArg Prod.fst he
  change (tileMove b k v).1 = b.center.1 + (j : ℝ) at hs
  rcases lt_trichotomy k j with (hn|hn|hn)
  · have hj : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show k + 1 ≤ j by omega)
    linarith [hm.1, hx.2]
  · subst j
    unfold tileMove at he
    have hzero : (movedFrom b k v).1 = 0 := by
      apply add_left_cancel (a := liftedCenter b k)
      simpa only [add_zero] using he
    exact (movedFrom b k v).2 hzero
  · have hj : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show j + 1 ≤ k by omega)
    linarith [hm.2, hx.1]

def stripDeformation (b : PeriodicStripGeometry) (v : I × PuncturedStrip b) : PuncturedStrip b :=
  ⟨tileMove b (tileIndex b v.2.1.1) v, tileMove_is_in_domain b _ _ (tileIndex_mem b _)⟩

theorem continuous_stripDeformation (b : PeriodicStripGeometry) : Continuous (stripDeformation b) := by
  let X : I × PuncturedStrip b → ℝ := fun v => v.2.1.1
  have hX : Continuous X := continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hLF := (tileInterval_locallyFinite b).preimage_continuous hX
  apply Continuous.subtype_mk
  apply hLF.continuous
  · rw [Set.eq_univ_iff_forall]; intro v
    exact mem_iUnion.mpr ⟨tileIndex b (X v), tileIndex_mem b (X v)⟩
  · intro k
    exact isClosed_Icc.preimage hX
  · intro k
    apply (continuous_tileMove b k).continuousOn.congr
    intro v hv
    exact (tileMove_agree b v hv (tileIndex_mem b (X v))).symm

theorem stripDeformation_zero (b : PeriodicStripGeometry) (p : PuncturedStrip b) :
    stripDeformation b (0,p) = p := by
  apply Subtype.ext
  let k := tileIndex b p.1.1
  change liftedCenter b k +
      (radialRectangleHomotopy (extents b) (0, translatedFrom b k p)).1 = p.1
  rw [radialRectangleHomotopy_zero]
  change liftedCenter b k + (p.1 - liftedCenter b k) = p.1
  abel

theorem stripDeformation_one_on_ladder (b : PeriodicStripGeometry) (p : PuncturedStrip b) :
    stripDeformation b (1,p) ∈ ladder b := by
  let k := tileIndex b p.1.1
  have hg := radialRectangleHomotopy_reaches_boundary (extents b) (translatedFrom b k p)
  rcases ((rectangleGauge_one_iff_literal_boundary _ _).mp hg).2.2 with (h|h|h|h)
  · right; right
    refine ⟨k, ?_⟩
    change b.center.1 + (k : ℝ) + (movedFrom b k (1,p)).1.1 = b.seam + (k : ℝ)
    change (movedFrom b k (1,p)).1.1 = -(b.center.1 - b.seam) at h
    linarith
  · right; right
    refine ⟨k + 1, ?_⟩
    change b.center.1 + (k : ℝ) + (movedFrom b k (1,p)).1.1 = b.seam + ((k + 1 : ℤ) : ℝ)
    change (movedFrom b k (1,p)).1.1 = b.seam + 1 - b.center.1 at h
    push_cast
    linarith
  · left
    change b.center.2 + (movedFrom b k (1,p)).1.2 = b.lower
    change (movedFrom b k (1,p)).1.2 = -(b.center.2 - b.lower) at h
    linarith
  · right; left
    change b.center.2 + (movedFrom b k (1,p)).1.2 = b.upper
    change (movedFrom b k (1,p)).1.2 = b.upper - b.center.2 at h
    linarith

#print axioms tileInterval_locallyFinite
#print axioms continuous_stripDeformation
#print axioms stripDeformation_zero
#print axioms stripDeformation_one_on_ladder
end CannasHarness.Ch05PeriodicPuncturedStripRetraction
