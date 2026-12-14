import CannasHarness.HW23ActualStockBorelBundle
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith

/-! HW23(2c), footnote 20: the true bottom-and-left retraction of a closed
cell in the parameter square, and the corresponding local step for lifting
an unchanged base clock through a genuine Borel chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

noncomputable section
open Set Function Topology Bundle
open scoped unitInterval

namespace CannasHarness.Smooth.HW23ActualBorelSquareCell

open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualStockBorelBundle

/-- The actual closed cell in the unit-interval square. -/
def squareClockCell (a b c d : I) : Set (I × I) :=
  Icc a b ×ˢ Icc c d

/-- The actual entry seam: the bottom side followed by the left side. -/
def squareClockEntry (a b c d : I) : Set (I × I) :=
  (Icc a b ×ˢ {c}) ∪ ({a} ×ˢ Icc c d)

theorem squareClockCell_closed (a b c d : I) : IsClosed (squareClockCell a b c d) :=
  isClosed_Icc.prod isClosed_Icc

theorem squareClockEntry_closed (a b c d : I) : IsClosed (squareClockEntry a b c d) :=
  (isClosed_Icc.prod isClosed_singleton).union (isClosed_singleton.prod isClosed_Icc)

theorem squareClockEntry_subset_cell {a b c d : I} (hab : a ≤ b) (hcd : c ≤ d) :
    squareClockEntry a b c d ⊆ squareClockCell a b c d := by
  rintro ⟨x,y⟩ (h|h)
  · have hy : y = c := mem_singleton_iff.mp h.2
    subst y
    exact ⟨h.1,⟨le_rfl,hcd⟩⟩
  · have hx : x = a := mem_singleton_iff.mp h.1
    subst x
    exact ⟨⟨le_rfl,hab⟩,h.2⟩

def squareClockEntryIncl {a b c d : I} (hab : a ≤ b) (hcd : c ≤ d) :
    C(squareClockEntry a b c d,squareClockCell a b c d) :=
  ⟨fun z ↦ ⟨z.val,squareClockEntry_subset_cell hab hcd z.property⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- Translation parallel to the actual southwest diagonal, without division
by either side length, so it also makes sense on collapsed cells. -/
def squareClockSlideAmount (a c : I) (z : I × I) : ℝ :=
  min ((z.1 : ℝ) - (a : ℝ)) ((z.2 : ℝ) - (c : ℝ))

theorem squareClockSlideAmount_continuous (a c : I) : Continuous (squareClockSlideAmount a c) :=
  ((continuous_subtype_val.comp continuous_fst).sub continuous_const).min
    ((continuous_subtype_val.comp continuous_snd).sub continuous_const)

private theorem squareClockSlide_bounds {a b c d : I} (z : squareClockCell a b c d) :
    (a : ℝ) ≤ (z.val.1 : ℝ) - squareClockSlideAmount a c z.val ∧
    (z.val.1 : ℝ) - squareClockSlideAmount a c z.val ≤ (b : ℝ) ∧
    (c : ℝ) ≤ (z.val.2 : ℝ) - squareClockSlideAmount a c z.val ∧
    (z.val.2 : ℝ) - squareClockSlideAmount a c z.val ≤ (d : ℝ) := by
  have hax : (a : ℝ) ≤ (z.val.1 : ℝ) := z.property.1.1
  have hxb : (z.val.1 : ℝ) ≤ (b : ℝ) := z.property.1.2
  have hcy : (c : ℝ) ≤ (z.val.2 : ℝ) := z.property.2.1
  have hyd : (z.val.2 : ℝ) ≤ (d : ℝ) := z.property.2.2
  have h0 : 0 ≤ squareClockSlideAmount a c z.val :=
    le_min (sub_nonneg.mpr hax) (sub_nonneg.mpr hcy)
  have hx : squareClockSlideAmount a c z.val ≤ (z.val.1 : ℝ) - (a : ℝ) := min_le_left _ _
  have hy : squareClockSlideAmount a c z.val ≤ (z.val.2 : ℝ) - (c : ℝ) := min_le_right _ _
  exact ⟨by linarith only [hx],by linarith only [h0,hxb],
    by linarith only [hy],by linarith only [h0,hyd]⟩

def squareClockSlidePoint {a b c d : I} (z : squareClockCell a b c d) : I × I :=
  let h := squareClockSlide_bounds z
  (⟨(z.val.1 : ℝ) - squareClockSlideAmount a c z.val,⟨a.property.1.trans h.1,
    h.2.1.trans b.property.2⟩⟩,
   ⟨(z.val.2 : ℝ) - squareClockSlideAmount a c z.val,⟨c.property.1.trans h.2.2.1,
    h.2.2.2.trans d.property.2⟩⟩)

theorem squareClockSlidePoint_coords {a b c d : I} (z : squareClockCell a b c d) :
    ((squareClockSlidePoint z).1 : ℝ) = (z.val.1 : ℝ) - squareClockSlideAmount a c z.val ∧
    ((squareClockSlidePoint z).2 : ℝ) = (z.val.2 : ℝ) - squareClockSlideAmount a c z.val :=
  ⟨rfl,rfl⟩

theorem squareClockSlidePoint_in_entry {a b c d : I} (z : squareClockCell a b c d) :
    squareClockSlidePoint z ∈ squareClockEntry a b c d := by
  have h := squareClockSlide_bounds z
  by_cases hxy : (z.val.1 : ℝ) - (a : ℝ) ≤ (z.val.2 : ℝ) - (c : ℝ)
  · have hx : (squareClockSlidePoint z).1 = a := by
      apply Subtype.ext
      rw [(squareClockSlidePoint_coords z).1,squareClockSlideAmount,min_eq_left hxy]
      linarith only
    exact Or.inr ⟨mem_singleton_iff.mpr hx,⟨h.2.2.1,h.2.2.2⟩⟩
  · have hy : (squareClockSlidePoint z).2 = c := by
      apply Subtype.ext
      rw [(squareClockSlidePoint_coords z).2,squareClockSlideAmount,
        min_eq_right (le_of_not_ge hxy)]
      linarith only
    exact Or.inl ⟨⟨h.1,h.2.1⟩,mem_singleton_iff.mpr hy⟩

/-- A genuine continuous map to the closed bottom/left seam of this same cell. -/
def squareClockEntryRetraction (a b c d : I) :
    C(squareClockCell a b c d,squareClockEntry a b c d) where
  toFun z := ⟨squareClockSlidePoint z,squareClockSlidePoint_in_entry z⟩
  continuous_toFun := by
    have hm : Continuous (fun z : squareClockCell a b c d ↦ squareClockSlideAmount a c z.val) :=
      (squareClockSlideAmount_continuous a c).comp continuous_subtype_val
    have hx : Continuous (fun z : squareClockCell a b c d ↦ (z.val.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hy : Continuous (fun z : squareClockCell a b c d ↦ (z.val.2 : ℝ)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    apply Continuous.subtype_mk
    exact ((hx.sub hm).subtype_mk _).prodMk ((hy.sub hm).subtype_mk _)

theorem squareClockEntryRetraction_leftInverse {a b c d : I} (hab : a ≤ b) (hcd : c ≤ d) :
    LeftInverse (squareClockEntryRetraction a b c d) (squareClockEntryIncl hab hcd) := by
  intro z
  have h0 : squareClockSlideAmount a c z.val = 0 := by
    rcases z.property with h | h
    · have hy : z.val.2 = c := mem_singleton_iff.mp h.2
      have hx : (a : ℝ) ≤ (z.val.1 : ℝ) := h.1.1
      rw [squareClockSlideAmount,hy,sub_self,min_eq_right (sub_nonneg.mpr hx)]
    · have hx : z.val.1 = a := mem_singleton_iff.mp h.1
      have hy : (c : ℝ) ≤ (z.val.2 : ℝ) := h.2.1
      rw [squareClockSlideAmount,hx,sub_self,min_eq_left (sub_nonneg.mpr hy)]
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change (z.val.1 : ℝ) - squareClockSlideAmount a c z.val = (z.val.1 : ℝ)
    rw [h0,sub_zero]
  · apply Subtype.ext
    change (z.val.2 : ℝ) - squareClockSlideAmount a c z.val = (z.val.2 : ℝ)
    rw [h0,sub_zero]

section Chart

variable {B F Z : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace Z]
  {p : Z → B} {a b c d : I}

private theorem squareClockEntryLifts_in_source (T : Trivialization F p)
    (hab : a ≤ b) (hcd : c ≤ d)
    (H : C(squareClockCell a b c d,B)) (L : C(squareClockEntry a b c d,Z))
    (hH : ∀ z, H z ∈ T.baseSet) (hL : ∀ z, p (L z) = H (squareClockEntryIncl hab hcd z))
    (z : squareClockEntry a b c d) : L z ∈ T.source :=
  T.mem_source.mpr ((hL z).symm ▸ hH (squareClockEntryIncl hab hcd z))

/-- Extend the actual chart fiber coordinate by the retraction; use the
original base map H at the point itself, not at its retracted image. -/
def squareClockChartExtend (T : Trivialization F p) (hab : a ≤ b) (hcd : c ≤ d)
    (H : C(squareClockCell a b c d,B)) (L : C(squareClockEntry a b c d,Z))
    (hH : ∀ z, H z ∈ T.baseSet) (hL : ∀ z, p (L z) = H (squareClockEntryIncl hab hcd z)) :
    C(squareClockCell a b c d,Z) := by
  let R := squareClockEntryRetraction a b c d
  let K : squareClockCell a b c d → B × F := fun z ↦ (H z,(T (L (R z))).2)
  have hTL : Continuous (T ∘ L) := T.continuousOn_toFun.comp_continuous L.continuous
    (squareClockEntryLifts_in_source T hab hcd H L hH hL)
  have hK : Continuous K := H.continuous.prodMk (hTL.snd.comp R.continuous)
  exact ⟨T.toOpenPartialHomeomorph.symm ∘ K,
    T.continuousOn_invFun.comp_continuous hK (fun z ↦ T.mem_target.mpr (hH z))⟩

theorem squareClockChartExtend_projection (T : Trivialization F p) (hab : a ≤ b) (hcd : c ≤ d)
    (H : C(squareClockCell a b c d,B)) (L : C(squareClockEntry a b c d,Z))
    (hH : ∀ z, H z ∈ T.baseSet) (hL : ∀ z, p (L z) = H (squareClockEntryIncl hab hcd z))
    (z : squareClockCell a b c d) :
    p (squareClockChartExtend T hab hcd H L hH hL z) = H z :=
  T.proj_symm_apply (T.mem_target.mpr (hH z))

theorem squareClockChartExtend_entry (T : Trivialization F p) (hab : a ≤ b) (hcd : c ≤ d)
    (H : C(squareClockCell a b c d,B)) (L : C(squareClockEntry a b c d,Z))
    (hH : ∀ z, H z ∈ T.baseSet) (hL : ∀ z, p (L z) = H (squareClockEntryIncl hab hcd z))
    (z : squareClockEntry a b c d) :
    squareClockChartExtend T hab hcd H L hH hL (squareClockEntryIncl hab hcd z) = L z := by
  change T.toOpenPartialHomeomorph.symm
    (H (squareClockEntryIncl hab hcd z),
      (T (L (squareClockEntryRetraction a b c d (squareClockEntryIncl hab hcd z)))).2) = L z
  rw [squareClockEntryRetraction_leftInverse hab hcd z]
  have hs := squareClockEntryLifts_in_source T hab hcd H L hH hL z
  have hpair : (H (squareClockEntryIncl hab hcd z),(T (L z)).2) = T (L z) :=
    Prod.ext ((hL z).symm.trans (T.coe_fst hs).symm) rfl
  rw [hpair]
  exact T.toOpenPartialHomeomorph.left_inv hs

end Chart

section Actual

variable (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
  [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousVAdd G P] [ContinuousVAdd G E]
  {a b c d : I} {U : Set (OrbitSpace G P)}

/-- In the very same actual Borel quotient, an existing lift along the two
entry sides extends over a true closed cell lying in one principal chart. -/
theorem actualBorel_squareClockCell_extend (C : PrincipalOpenCoordinates G P U)
    (hab : a ≤ b) (hcd : c ≤ d)
    (H : C(squareClockCell a b c d,OrbitSpace G P))
    (L : C(squareClockEntry a b c d,BorelSpace G P E))
    (hH : ∀ z, H z ∈ U)
    (hL : ∀ z, borelProjection G P E (L z) = H (squareClockEntryIncl hab hcd z)) :
    ∃ M : C(squareClockCell a b c d,BorelSpace G P E),
      (∀ z, borelProjection G P E (M z) = H z) ∧
      M.comp (squareClockEntryIncl hab hcd) = L := by
  let T := actualBorelTrivialization G P E C
  refine ⟨squareClockChartExtend T hab hcd H L hH hL,
    squareClockChartExtend_projection T hab hcd H L hH hL,?_⟩
  ext z
  exact squareClockChartExtend_entry T hab hcd H L hH hL z

end Actual

#print axioms squareClockCell_closed
#print axioms squareClockEntry_closed
#print axioms squareClockSlidePoint_coords
#print axioms squareClockEntryRetraction
#print axioms squareClockEntryRetraction_leftInverse
#print axioms squareClockChartExtend_projection
#print axioms squareClockChartExtend_entry
#print axioms actualBorel_squareClockCell_extend
end CannasHarness.Smooth.HW23ActualBorelSquareCell
