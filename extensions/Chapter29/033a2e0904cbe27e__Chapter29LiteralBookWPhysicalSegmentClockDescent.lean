import CannasHarness.Chapter29LiteralBookWPhysicalSegmentClock

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookWPhysicalSegmentClockDescent
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentHausdorff
open CannasHarness.Chapter29LiteralBookWPhysicalActiveRegion
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportWindow
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentActive
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentCylinder
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentClock

/-- Product descent through a closed compact-to-Hausdorff
surjection. This is used only with the literal cylinder class. -/
private theorem continuous_descend_compact_product {I X Y Z : Type}
    [TopologicalSpace I] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace I] [CompactSpace X] [T2Space I] [T2Space Y]
    (f : X → Y) (hf : Continuous f) (hfs : Surjective f) (g : I × Y → Z)
    (hg : Continuous (fun z : I × X => g (z.1,f z.2))) : Continuous g := by
  let fI : I × X → I × Y := fun z => (z.1,f z.2)
  have hfI : Continuous fI := continuous_fst.prodMk (hf.comp continuous_snd)
  have hs : Surjective fI := fun ⟨i,y⟩ => by
    obtain ⟨x,rfl⟩ := hfs y
    exact ⟨(i,x),rfl⟩
  exact (hfI.isClosedMap.isQuotientMap hfI hs).continuous_iff.mpr hg

variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "T" => (K → BookAddCircle)
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "τ" => BookWCrossSupportClock
local notation "z₀" => bookWCrossSupportClockZero
local notation "z₁" => bookWCrossSupportClockOne
local notation "κ" => bookWPhysicalSegmentClockMul
local notation "A" => bookWPhysicalExactActiveSet normal bound rows
local notation "B" => bookWPhysicalSegmentMiddleActive normal bound rows
local notation "H" => bookWPhysicalRegionPhaseGroup normal rows
local notation "V" => (fun C : Set ↥rows => T ⧸ H C)
local notation "p₀" => bookWPhysicalSegmentLeftCollapse normal bound rows
local notation "p₁" => bookWPhysicalSegmentRightCollapse normal bound rows
local notation "C" => BookWPhysicalSegmentDoubleCylinder normal bound rows
local notation "S" => bookWPhysicalSegmentCylinderSetoid normal bound rows
local notation "R" => bookWPhysicalSegmentCylinderRel normal bound rows
local notation "cl" => bookWPhysicalSegmentCylinderClass normal bound rows
local notation "Φ" => bookWPhysicalSegmentCylinderHomeo normal bound rows

private theorem bookWPhysicalSegmentClock_respects
    (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁)
    (hi : Injective (p₁ q₀ q₁)) (s : τ)
    (x y : τ × V (B q₀ q₁)) (h : R q₀ q₁ x y) :
    R q₀ q₁ (κ s x.1,x.2) (κ s y.1,y.2) := by
  classical
  obtain ⟨t,u⟩ := x
  obtain ⟨t',v⟩ := y
  have htt : t = t' := h.1
  subst t'
  by_cases h0 : t = z₀
  · subst t
    rw [bookWPhysicalSegmentClockMul_right_zero]
    exact h
  · have hg := (bookWPhysicalSegmentCylinderRel_same_time normal bound rows hβ q₀ q₁ t u v).mpr h
    have huv : u = v := by
      by_cases h1 : t = z₁
      · subst t
        exact hi ((bookWPhysicalSegmentPhaseMap_right_eq_iff normal bound rows hβ q₀ q₁ u v).mp hg)
      · have hpos : 0 < t.val := lt_of_le_of_ne t.property.1
          (Ne.symm (fun ht : t.val = 0 => h0 (Subtype.ext ht)))
        have hlt : t.val < 1 := lt_of_le_of_ne t.property.2
          (fun ht : t.val = 1 => h1 (Subtype.ext ht))
        exact (bookWPhysicalSegmentPhaseMap_middle_eq_iff normal bound rows hβ q₀ q₁ t hpos hlt u v).mp hg
    subst v
    exact (S hβ q₀ q₁ hne).iseqv.refl _

/-- The time action is defined directly on the literal class
relation. In particular this definition does not assume a
pre-existing action on the compact quotient. -/
def bookWPhysicalSegmentAdvance (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁)
    (hi : Injective (p₁ q₀ q₁)) (s : τ) : C hβ q₀ q₁ hne → C hβ q₀ q₁ hne :=
  Quotient.lift (fun x : τ × V (B q₀ q₁) => cl hβ q₀ q₁ hne (κ s x.1,x.2))
    (fun x y h => Quotient.sound
      (bookWPhysicalSegmentClock_respects normal bound rows hβ q₀ q₁ hne hi s x y h))

local notation "D" => bookWPhysicalSegmentAdvance normal bound rows

theorem bookWPhysicalSegmentAdvance_class (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁)
    (hi : Injective (p₁ q₀ q₁)) (s t : τ) (v : V (B q₀ q₁)) :
    D hβ q₀ q₁ hne hi s (cl hβ q₀ q₁ hne (t,v)) = cl hβ q₀ q₁ hne (κ s t,v) := rfl

theorem bookWPhysicalSegmentAdvance_continuous (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁)
    (hi : Injective (p₁ q₀ q₁)) :
    Continuous (fun z : τ × C hβ q₀ q₁ hne => D hβ q₀ q₁ hne hi z.1 z.2) := by
  let X := τ × V (B q₀ q₁)
  let Y := C hβ q₀ q₁ hne
  let f : X → Y := cl hβ q₀ q₁ hne
  let d : τ × Y → Y := fun z => D hβ q₀ q₁ hne hi z.1 z.2
  letI : CompactSpace τ := isCompact_iff_compactSpace.mp isCompact_Icc
  letI := bookWPhysicalPhaseQuotient_compact normal rows (B q₀ q₁)
  letI := bookWPhysicalQuotient_t2 normal bound rows
  letI : T2Space Y := (Φ hβ q₀ q₁ hne).symm.t2Space
  have hf : Continuous f := continuous_quotient_mk'
  have hs : Surjective f :=
    (isQuotientMap_quotient_mk' (s := S hβ q₀ q₁ hne)).surjective
  have hp : Continuous (fun z : τ × X => (z.1,z.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hm : Continuous (fun z : τ × X => κ z.1 z.2.1) :=
    bookWPhysicalSegmentClockMul_continuous.comp hp
  have hy : Continuous (fun z : τ × X => (κ z.1 z.2.1,z.2.2)) :=
    hm.prodMk (continuous_snd.comp continuous_snd)
  exact continuous_descend_compact_product f hf hs d (hf.comp hy)

theorem bookWPhysicalSegmentAdvance_one (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁)
    (hi : Injective (p₁ q₀ q₁)) (x : C hβ q₀ q₁ hne) :
    D hβ q₀ q₁ hne hi z₁ x = x := by
  obtain ⟨⟨t,v⟩,rfl⟩ := Quotient.exists_rep x
  change D hβ q₀ q₁ hne hi z₁ (cl hβ q₀ q₁ hne (t,v)) = cl hβ q₀ q₁ hne (t,v)
  rw [bookWPhysicalSegmentAdvance_class,bookWPhysicalSegmentClockMul_left_one]

theorem bookWPhysicalSegmentAdvance_zero_class (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁)
    (hi : Injective (p₁ q₀ q₁)) (t : τ) (v : V (B q₀ q₁)) :
    D hβ q₀ q₁ hne hi z₀ (cl hβ q₀ q₁ hne (t,v)) = cl hβ q₀ q₁ hne (z₀,v) := by
  rw [bookWPhysicalSegmentAdvance_class,bookWPhysicalSegmentClockMul_left_zero]

theorem bookWPhysicalSegmentAdvance_fixed_left (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁)
    (hi : Injective (p₁ q₀ q₁)) (s : τ) (v : V (B q₀ q₁)) :
    D hβ q₀ q₁ hne hi s (cl hβ q₀ q₁ hne (z₀,v)) = cl hβ q₀ q₁ hne (z₀,v) := by
  rw [bookWPhysicalSegmentAdvance_class,bookWPhysicalSegmentClockMul_right_zero]

theorem bookWPhysicalSegmentAdvance_assoc (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁)
    (hi : Injective (p₁ q₀ q₁)) (s t : τ) (x : C hβ q₀ q₁ hne) :
    D hβ q₀ q₁ hne hi s (D hβ q₀ q₁ hne hi t x) = D hβ q₀ q₁ hne hi (κ s t) x := by
  obtain ⟨⟨r,v⟩,rfl⟩ := Quotient.exists_rep x
  change D hβ q₀ q₁ hne hi s (D hβ q₀ q₁ hne hi t (cl hβ q₀ q₁ hne (r,v))) =
    D hβ q₀ q₁ hne hi (κ s t) (cl hβ q₀ q₁ hne (r,v))
  simp only [bookWPhysicalSegmentAdvance_class,bookWPhysicalSegmentClockMul_assoc]

/-- A far-endpoint collapse obstructs this very clock, even as
a set map: at any strictly interior time, a collapsed pair
would be sent to two different interior phases. -/
theorem bookWPhysicalSegmentAdvance_injective_right_of_exists
    (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁)
    (s : τ) (h0 : 0 < s.val) (h1 : s.val < 1)
    (f : C hβ q₀ q₁ hne → C hβ q₀ q₁ hne)
    (hf : ∀ t (v : V (B q₀ q₁)), f (cl hβ q₀ q₁ hne (t,v)) = cl hβ q₀ q₁ hne (κ s t,v)) :
    Injective (p₁ q₀ q₁) := by
  intro u v huv
  have hz : cl hβ q₀ q₁ hne (z₁,u) = cl hβ q₀ q₁ hne (z₁,v) := by
    apply (Φ hβ q₀ q₁ hne).injective
    simp only [bookWPhysicalSegmentCylinderHomeo_class]
    exact (bookWPhysicalSegmentPhaseMap_right_eq_iff normal bound rows hβ q₀ q₁ u v).mpr huv
  have he := congrArg f hz
  rw [hf z₁ u,hf z₁ v,bookWPhysicalSegmentClockMul_right_one] at he
  have hp := congrArg (Φ hβ q₀ q₁ hne) he
  simp only [bookWPhysicalSegmentCylinderHomeo_class] at hp
  exact (bookWPhysicalSegmentPhaseMap_middle_eq_iff normal bound rows hβ q₀ q₁ s h0 h1 u v).mp hp

theorem bookWPhysicalSegmentAdvance_exists_iff
    (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁) :
    (∃ f : τ × C hβ q₀ q₁ hne → C hβ q₀ q₁ hne, Continuous f ∧
      ∀ (s t : τ) (v : V (B q₀ q₁)), f (s,cl hβ q₀ q₁ hne (t,v)) = cl hβ q₀ q₁ hne (κ s t,v)) ↔
    H (B q₀ q₁) = H (A q₁) := by
  rw [← bookWPhysicalSegmentRightCollapse_injective_iff normal bound rows q₀ q₁]
  constructor
  · rintro ⟨f,_,hf⟩
    let s : τ := ⟨1/2,by constructor <;> norm_num⟩
    exact bookWPhysicalSegmentAdvance_injective_right_of_exists normal bound rows hβ q₀ q₁ hne s
      (by norm_num [s]) (by norm_num [s]) (fun x => f (s,x)) (hf s)
  · intro hi
    exact ⟨fun z => D hβ q₀ q₁ hne hi z.1 z.2,
      bookWPhysicalSegmentAdvance_continuous normal bound rows hβ q₀ q₁ hne hi,
      bookWPhysicalSegmentAdvance_class normal bound rows hβ q₀ q₁ hne hi⟩

#print axioms bookWPhysicalSegmentAdvance_class
#print axioms bookWPhysicalSegmentAdvance_continuous
#print axioms bookWPhysicalSegmentAdvance_one
#print axioms bookWPhysicalSegmentAdvance_zero_class
#print axioms bookWPhysicalSegmentAdvance_fixed_left
#print axioms bookWPhysicalSegmentAdvance_assoc
#print axioms bookWPhysicalSegmentAdvance_injective_right_of_exists
#print axioms bookWPhysicalSegmentAdvance_exists_iff
end CannasHarness.Chapter29LiteralBookWPhysicalSegmentClockDescent
