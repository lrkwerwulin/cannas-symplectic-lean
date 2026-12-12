import CannasHarness.Chapter05OppositeTwistLiftCrossing
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Algebra.Field

/-! Real open rectangles in the interior strip are genuine disks. At width
less than one their projected annulus sets are open disks, with a native
sheet of the actual quotient map, disjoint from all nonzero deck translates.
This is the lifted-disk distinction in Franks's corrected hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Filter Topology
namespace CannasHarness.Ch05NativeStripDisk
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing

def stripDeck (k : ℤ) : ClosedStrip ≃ₜ ClosedStrip :=
  (Homeomorph.addRight (k : ℝ)).prodCongr (Homeomorph.refl _)

@[simp] theorem stripDeck_apply (k : ℤ) (p : ClosedStrip) :
    stripDeck k p = (p.1 + (k : ℝ), p.2) := rfl

theorem continuous_annulusCover : Continuous annulusCover :=
  ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst).prodMk continuous_snd

theorem isOpenMap_annulusCover : IsOpenMap annulusCover :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).isOpenMap.prodMap IsOpenMap.id

theorem annulusCover_eq_iff_deck (p q : ClosedStrip) :
    annulusCover p = annulusCover q ↔ ∃ k : ℤ, p = stripDeck k q := by
  constructor
  · intro h
    have h₁ : (p.1 : AddCircle (1 : ℝ)) = (q.1 : AddCircle (1 : ℝ)) :=
      congrArg Prod.fst h
    have h₂ : p.2 = q.2 := congrArg (fun z : ClosedAnnulus => z.2) h
    have hzero : ((p.1 - q.1 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, h₁, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hzero
    have hk' : (k : ℝ) = p.1 - q.1 := by simpa [zsmul_eq_mul] using hk
    exact ⟨k, Prod.ext (by dsimp; linarith) h₂⟩
  · rintro ⟨k, rfl⟩
    have hk : (((k : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by simp [zsmul_eq_mul]⟩
    apply Prod.ext
    · change ((q.1 + (k : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (q.1 : AddCircle (1 : ℝ))
      rw [AddCircle.coe_add, hk, add_zero]
    · rfl

/-- The full actual preimage of a projected set is precisely its deck translates. -/
theorem preimage_projected_eq_deck_union (U : Set ClosedStrip) :
    annulusCover ⁻¹' (annulusCover '' U) = ⋃ k : ℤ, stripDeck k '' U := by
  ext p
  constructor
  · rintro ⟨q, hqU, hqp⟩
    obtain ⟨k, hk⟩ := (annulusCover_eq_iff_deck p q).mp hqp.symm
    exact mem_iUnion.mpr ⟨k, q, hqU, hk.symm⟩
  · intro hp
    obtain ⟨k, q, hqU, hqp⟩ := mem_iUnion.mp hp
    exact ⟨q, hqU, ((annulusCover_eq_iff_deck p q).mpr ⟨k, hqp.symm⟩).symm⟩

def stripInterior : Set ClosedStrip := {p | (p.2 : ℝ) ∈ Ioo (-1) 1}

def radialInterior : Set Radius := {r | (r : ℝ) ∈ Ioo (-1) 1}

def radialSlice (c d : ℝ) : Set Radius := {r | (r : ℝ) ∈ Ioo c d}

def stripRectangle (a b c d : ℝ) : Set ClosedStrip := Ioo a b ×ˢ radialSlice c d

theorem isOpen_radialSlice (c d : ℝ) : IsOpen (radialSlice c d) :=
  isOpen_Ioo.preimage continuous_subtype_val

theorem isOpen_stripRectangle (a b c d : ℝ) : IsOpen (stripRectangle a b c d) :=
  isOpen_Ioo.prod (isOpen_radialSlice c d)

theorem stripRectangle_interior {a b c d : ℝ} (hc : -1 ≤ c) (hd : d ≤ 1) :
    stripRectangle a b c d ⊆ stripInterior := fun _ hp =>
  ⟨hc.trans_lt hp.2.1, hp.2.2.trans_le hd⟩

private def realIntervalPlaneCoordinate (a b : ℝ) (hab : a < b) :
    Ioo a b ≃ₜ ℝ := by
  let u : ℝ := (b - a) / Real.pi
  let v : ℝ := (a + b) / 2
  have hu : 0 < u := div_pos (sub_pos.mpr hab) Real.pi_pos
  let H : ℝ ≃ₜ ℝ := affineHomeomorph u v hu.ne'
  have hl : u * (-(Real.pi / 2)) + v = a := by
    dsimp [u, v]
    field_simp [Real.pi_ne_zero]
    ring
  have hr : u * (Real.pi / 2) + v = b := by
    dsimp [u, v]
    field_simp [Real.pi_ne_zero]
    ring
  have him : H '' Ioo (-(Real.pi / 2)) (Real.pi / 2) = Ioo a b := by
    rw [show H = affineHomeomorph u v hu.ne' from rfl,
      affineHomeomorph_image_Ioo u v _ _ hu, hl, hr]
  exact ((H.image _).trans (Homeomorph.setCongr him)).symm.trans Real.tanOrderIso.toHomeomorph

private def radialSliceCoordinate {c d : ℝ} (hc : -1 ≤ c) (hd : d ≤ 1) :
    radialSlice c d ≃ₜ Ioo c d where
  toFun r := ⟨r.1, r.2⟩
  invFun r := ⟨⟨r.1, hc.trans r.2.1.le, r.2.2.le.trans hd⟩, r.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- A native topological disk chart on the actual open rectangle. -/
def stripRectangle_disk {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hc : -1 ≤ c) (hd : d ≤ 1) : stripRectangle a b c d ≃ₜ (ℝ × ℝ) :=
  (Homeomorph.Set.prod _ _).trans <|
    (realIntervalPlaneCoordinate a b hab).prodCongr
      ((radialSliceCoordinate hc hd).trans (realIntervalPlaneCoordinate c d hcd))

private theorem deck_eq_zero_of_same_narrow_box {a b c d : ℝ} (hw : b - a < 1)
    {p q : ClosedStrip} (hp : p ∈ stripRectangle a b c d)
    (hq : q ∈ stripRectangle a b c d) {k : ℤ} (heq : p = stripDeck k q) : k = 0 := by
  have h₁ : p.1 ∈ Ioo a b := hp.1
  have h₂ : q.1 ∈ Ioo a b := hq.1
  have hd : p.1 = q.1 + (k : ℝ) := congrArg Prod.fst heq
  have hpos : (k : ℝ) < 1 := by linarith [h₁.2, h₂.1]
  have hneg : (-1 : ℝ) < (k : ℝ) := by linarith [h₁.1, h₂.2]
  have hpos' : k < (1 : ℤ) := by exact_mod_cast hpos
  have hneg' : (-1 : ℤ) < k := by exact_mod_cast hneg
  omega

/-- Width less than the deck period makes the rectangle a single genuine sheet,
not merely a set on which one can assign an angular coordinate. -/
theorem stripRectangle_no_deck_overlap {a b c d : ℝ} (hw : b - a < 1)
    {k : ℤ} (hk : k ≠ 0) :
    Disjoint (stripRectangle a b c d) (stripDeck k '' stripRectangle a b c d) := by
  rw [Set.disjoint_left]
  rintro p hp ⟨q, hq, heq⟩
  exact hk (deck_eq_zero_of_same_narrow_box hw hp hq heq.symm)

theorem stripRectangle_cover_injOn {a b c d : ℝ} (hw : b - a < 1) :
    InjOn annulusCover (stripRectangle a b c d) := by
  intro p hp q hq heq
  obtain ⟨k, hk⟩ := (annulusCover_eq_iff_deck p q).mp heq
  have h' := deck_eq_zero_of_same_narrow_box hw hp hq hk
  simpa [h'] using hk

theorem stripRectangle_cover_openEmbedding {a b c d : ℝ} (hw : b - a < 1) :
    IsOpenEmbedding (fun p : stripRectangle a b c d => annulusCover p.1) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact continuous_annulusCover.comp continuous_subtype_val
  · intro p q h
    exact Subtype.ext (stripRectangle_cover_injOn hw p.2 q.2 h)
  · exact isOpenMap_annulusCover.comp
      (isOpen_stripRectangle a b c d).isOpenEmbedding_subtypeVal.isOpenMap

/-- The actual quotient map identifies the rectangle with its exact image. -/
def stripRectangle_projectedHomeomorph {a b c d : ℝ} (hw : b - a < 1) :
    stripRectangle a b c d ≃ₜ annulusCover '' stripRectangle a b c d :=
  (stripRectangle_cover_openEmbedding hw).isEmbedding.toHomeomorph.trans <|
    Homeomorph.setCongr (by ext p; simp)

@[simp] theorem stripRectangle_projectedHomeomorph_apply {a b c d : ℝ}
    (hw : b - a < 1) (p : stripRectangle a b c d) :
    (stripRectangle_projectedHomeomorph hw p : ClosedAnnulus) = annulusCover p.1 := rfl

/-- The projected set is open and is a genuine topological disk on the actual
annulus. Its chart is constructed from the injective sheet, not supplied. -/
theorem stripRectangle_projected_disk {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hc : -1 ≤ c) (hd : d ≤ 1) (hw : b - a < 1) :
    IsOpen (annulusCover '' stripRectangle a b c d) ∧
      Nonempty ((annulusCover '' stripRectangle a b c d) ≃ₜ (ℝ × ℝ)) :=
  ⟨isOpenMap_annulusCover _ (isOpen_stripRectangle a b c d),
    ⟨(stripRectangle_projectedHomeomorph hw).symm.trans (stripRectangle_disk hab hcd hc hd)⟩⟩

#print axioms annulusCover_eq_iff_deck
#print axioms preimage_projected_eq_deck_union
#print axioms stripRectangle_disk
#print axioms stripRectangle_no_deck_overlap
#print axioms stripRectangle_cover_openEmbedding
#print axioms stripRectangle_projected_disk
end CannasHarness.Ch05NativeStripDisk
