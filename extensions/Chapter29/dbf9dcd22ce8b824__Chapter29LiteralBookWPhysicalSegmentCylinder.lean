import CannasHarness.Chapter29LiteralBookWPhysicalSegmentPhaseMap
import Mathlib.Topology.Homeomorph.Lemmas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2750000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookWPhysicalSegmentCylinder
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalActiveRegion
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportWindow
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportPhase
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentHausdorff
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentActive
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentPhaseMap

variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "T" => (K → BookAddCircle)
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "τ" => BookWCrossSupportClock
local notation "z₀" => bookWCrossSupportClockZero
local notation "z₁" => bookWCrossSupportClockOne
local notation "ell" => bookWPhysicalCrossPositiveTarget normal bound rows
local notation "A" => bookWPhysicalExactActiveSet normal bound rows
local notation "B" => bookWPhysicalSegmentMiddleActive normal bound rows
local notation "H" => bookWPhysicalRegionPhaseGroup normal rows
local notation "V" => (fun C : Set ↥rows => T ⧸ H C)
local notation "m" => (fun C : Set ↥rows => QuotientAddGroup.mk' (H C))
local notation "c" => bookWPhysicalPhaseCollapse normal rows
local notation "Y" => BookWPhysicalSegmentPreimage normal bound rows
local notation "G" => bookWPhysicalSegmentPhaseMap normal bound rows

def bookWPhysicalSegmentLeftCollapse (q₀ q₁ : P) : V (B q₀ q₁) →+ V (A q₀) :=
  c Set.inter_subset_left

def bookWPhysicalSegmentRightCollapse (q₀ q₁ : P) : V (B q₀ q₁) →+ V (A q₁) :=
  c Set.inter_subset_right

local notation "p₀" => bookWPhysicalSegmentLeftCollapse normal bound rows
local notation "p₁" => bookWPhysicalSegmentRightCollapse normal bound rows

omit [Fintype K] in
theorem bookWPhysicalSegmentEndpointCollapse_surjective (q₀ q₁ : P) :
    Surjective (p₀ q₀ q₁) ∧ Surjective (p₁ q₀ q₁) := by
  constructor
  · intro y
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (H (A q₀)) y
    exact ⟨m (B q₀ q₁) a,rfl⟩
  · intro y
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (H (A q₁)) y
    exact ⟨m (B q₀ q₁) a,rfl⟩

omit [Fintype K] in
theorem bookWPhysicalSegmentEndpointCollapse_continuous (q₀ q₁ : P) :
    Continuous (p₀ q₀ q₁) ∧ Continuous (p₁ q₀ q₁) :=
  ⟨bookWPhysicalPhaseCollapse_continuous normal rows Set.inter_subset_left,
    bookWPhysicalPhaseCollapse_continuous normal rows Set.inter_subset_right⟩

theorem bookWPhysicalSegmentPhaseMap_left_eq_iff (hβ : Surjective β) (q₀ q₁ : P) (u v : V (B q₀ q₁)) :
    G hβ q₀ q₁ (z₀,u) = G hβ q₀ q₁ (z₀,v) ↔ p₀ q₀ q₁ u = p₀ q₀ q₁ v := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (H (B q₀ q₁)) u
  obtain ⟨d,rfl⟩ := QuotientAddGroup.mk'_surjective (H (B q₀ q₁)) v
  change bookWPhysicalSegmentFullPhase normal bound rows hβ q₀ q₁ z₀ a =
    bookWPhysicalSegmentFullPhase normal bound rows hβ q₀ q₁ z₀ d ↔ m (A q₀) a = m (A q₀) d
  rw [bookWPhysicalSegmentFullPhase_eq_iff,bookWPhysicalSegmentLabel_zero]

theorem bookWPhysicalSegmentPhaseMap_right_eq_iff (hβ : Surjective β) (q₀ q₁ : P) (u v : V (B q₀ q₁)) :
    G hβ q₀ q₁ (z₁,u) = G hβ q₀ q₁ (z₁,v) ↔ p₁ q₀ q₁ u = p₁ q₀ q₁ v := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (H (B q₀ q₁)) u
  obtain ⟨d,rfl⟩ := QuotientAddGroup.mk'_surjective (H (B q₀ q₁)) v
  change bookWPhysicalSegmentFullPhase normal bound rows hβ q₀ q₁ z₁ a =
    bookWPhysicalSegmentFullPhase normal bound rows hβ q₀ q₁ z₁ d ↔ m (A q₁) a = m (A q₁) d
  rw [bookWPhysicalSegmentFullPhase_eq_iff,bookWPhysicalSegmentLabel_one]

theorem bookWPhysicalSegmentPhaseMap_middle_eq_iff (hβ : Surjective β) (q₀ q₁ : P) (t : τ)
    (h₀ : 0 < t.val) (h₁ : t.val < 1) (u v : V (B q₀ q₁)) :
    G hβ q₀ q₁ (t,u) = G hβ q₀ q₁ (t,v) ↔ u = v := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (H (B q₀ q₁)) u
  obtain ⟨d,rfl⟩ := QuotientAddGroup.mk'_surjective (H (B q₀ q₁)) v
  rw [bookWPhysicalSegmentPhaseMap_mk,bookWPhysicalSegmentPhaseMap_mk,
    bookWPhysicalSegmentFullPhase_eq_iff,bookWPhysicalSegmentActive_middle normal bound rows q₀ q₁ t h₀ h₁]

/-- The actual endpoint-fibre collapse relation. Points at distinct
times are never identified, and there is no extra interior collapse.
This relation is specified without referring to the topology of Qw. -/
def bookWPhysicalSegmentCylinderRel (q₀ q₁ : P) (u v : τ × V (B q₀ q₁)) : Prop := by
  classical
  exact u.1 = v.1 ∧
    if u.1 = z₀ then p₀ q₀ q₁ u.2 = p₀ q₀ q₁ v.2 else
      if u.1 = z₁ then p₁ q₀ q₁ u.2 = p₁ q₀ q₁ v.2 else u.2 = v.2

local notation "R" => bookWPhysicalSegmentCylinderRel normal bound rows

theorem bookWPhysicalSegmentCylinderRel_same_time (hβ : Surjective β) (q₀ q₁ : P) (t : τ)
    (u v : V (B q₀ q₁)) :
    G hβ q₀ q₁ (t,u) = G hβ q₀ q₁ (t,v) ↔ R q₀ q₁ (t,u) (t,v) := by
  classical
  by_cases ht : t = z₀
  · subst t
    simpa [bookWPhysicalSegmentCylinderRel] using
      bookWPhysicalSegmentPhaseMap_left_eq_iff normal bound rows hβ q₀ q₁ u v
  · by_cases hs : t = z₁
    · subst t
      simpa [bookWPhysicalSegmentCylinderRel,ht] using
        bookWPhysicalSegmentPhaseMap_right_eq_iff normal bound rows hβ q₀ q₁ u v
    · have h₀ : 0 < t.val := lt_of_le_of_ne t.property.1
        (Ne.symm (fun he : t.val = 0 => ht (Subtype.ext he)))
      have h₁ : t.val < 1 := lt_of_le_of_ne t.property.2
        (fun he : t.val = 1 => hs (Subtype.ext he))
      simpa [bookWPhysicalSegmentCylinderRel,ht,hs] using
        bookWPhysicalSegmentPhaseMap_middle_eq_iff normal bound rows hβ q₀ q₁ t h₀ h₁ u v

theorem bookWPhysicalSegmentCylinderRel_iff (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁)
    (u v : τ × V (B q₀ q₁)) :
    G hβ q₀ q₁ u = G hβ q₀ q₁ v ↔ R q₀ q₁ u v := by
  rcases u with ⟨t,z⟩
  rcases v with ⟨s,w⟩
  constructor
  · intro he
    have hq := congrArg (fun x : Y hβ q₀ q₁ => μ hβ x.val) he
    rw [bookWPhysicalSegmentPhaseMap_moment,bookWPhysicalSegmentPhaseMap_moment] at hq
    have ht : t = s := (bookWPhysicalSegmentLabel_injective normal bound rows q₀ q₁ hne)
      (Subtype.ext hq)
    subst s
    exact (bookWPhysicalSegmentCylinderRel_same_time normal bound rows hβ q₀ q₁ t z w).mp he
  · intro he
    have ht : t = s := he.1
    subst s
    exact (bookWPhysicalSegmentCylinderRel_same_time normal bound rows hβ q₀ q₁ t z w).mpr he

def bookWPhysicalSegmentCylinderSetoid (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁) :
    Setoid (τ × V (B q₀ q₁)) where
  r := R q₀ q₁
  iseqv := by
    let he x y := bookWPhysicalSegmentCylinderRel_iff normal bound rows hβ q₀ q₁ hne x y
    exact ⟨fun x => (he x x).mp rfl,fun {x y} h => (he y x).mp ((he x y).mpr h).symm,
      fun {x y z} h k => (he x z).mp (((he x y).mpr h).trans ((he y z).mpr k))⟩

local notation "S" => bookWPhysicalSegmentCylinderSetoid normal bound rows

/-- The double mapping cylinder in its endpoint-collapse model:
the product cylinder collapses the two specified endpoint fibres.
Both maps onto the literal endpoint phase quotients are surjective. -/
abbrev BookWPhysicalSegmentDoubleCylinder (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁) :=
  Quotient (S hβ q₀ q₁ hne)

local notation "C" => BookWPhysicalSegmentDoubleCylinder normal bound rows

def bookWPhysicalSegmentCylinderClass (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁)
    (z : τ × V (B q₀ q₁)) : C hβ q₀ q₁ hne :=
  Quotient.mk (S hβ q₀ q₁ hne) z

local notation "cl" => bookWPhysicalSegmentCylinderClass normal bound rows

def bookWPhysicalSegmentCylinderMap (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁) :
    C hβ q₀ q₁ hne → Y hβ q₀ q₁ :=
  Quotient.lift (G hβ q₀ q₁) (fun x y h =>
    (bookWPhysicalSegmentCylinderRel_iff normal bound rows hβ q₀ q₁ hne x y).mpr h)

local notation "Dmap" => bookWPhysicalSegmentCylinderMap normal bound rows

theorem bookWPhysicalSegmentCylinderMap_bijective (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁) :
    Bijective (Dmap hβ q₀ q₁ hne) := by
  constructor
  · intro x y h
    obtain ⟨u,rfl⟩ := Quotient.exists_rep x
    obtain ⟨v,rfl⟩ := Quotient.exists_rep y
    exact Quotient.sound ((bookWPhysicalSegmentCylinderRel_iff normal bound rows hβ q₀ q₁ hne u v).mp h)
  · intro y
    obtain ⟨u,hu⟩ := bookWPhysicalSegmentPhaseMap_surjective normal bound rows hβ q₀ q₁ y
    exact ⟨cl hβ q₀ q₁ hne u,hu⟩

theorem bookWPhysicalSegmentCylinderMap_continuous (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁) :
    Continuous (Dmap hβ q₀ q₁ hne) := by
  apply (isQuotientMap_quotient_mk' (s := S hβ q₀ q₁ hne)).continuous_iff.mpr
  exact bookWPhysicalSegmentPhaseMap_continuous normal bound rows hβ q₀ q₁

/-- Both topologies are intrinsic: a compact product cylinder with
its quotient topology, and the actual moment-segment subset of
the original Hausdorff orbit quotient. -/
def bookWPhysicalSegmentCylinderHomeo (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁) :
    C hβ q₀ q₁ hne ≃ₜ Y hβ q₀ q₁ := by
  letI : CompactSpace τ := isCompact_iff_compactSpace.mp isCompact_Icc
  letI := bookWPhysicalPhaseQuotient_compact normal rows (B q₀ q₁)
  letI := bookWPhysicalQuotient_t2 normal bound rows
  let e := Equiv.ofBijective (Dmap hβ q₀ q₁ hne)
    (bookWPhysicalSegmentCylinderMap_bijective normal bound rows hβ q₀ q₁ hne)
  exact Continuous.homeoOfEquivCompactToT2 (f := e)
    (bookWPhysicalSegmentCylinderMap_continuous normal bound rows hβ q₀ q₁ hne)

local notation "Φ" => bookWPhysicalSegmentCylinderHomeo normal bound rows

theorem bookWPhysicalSegmentCylinderHomeo_class (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁)
    (z : τ × V (B q₀ q₁)) :
    Φ hβ q₀ q₁ hne (cl hβ q₀ q₁ hne z) = G hβ q₀ q₁ z := rfl

theorem bookWPhysicalSegmentCylinderHomeo_moment (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁)
    (z : τ × V (B q₀ q₁)) :
    μ hβ (Φ hβ q₀ q₁ hne (cl hβ q₀ q₁ hne z)).val = (ell q₀ q₁ z.1).val :=
  bookWPhysicalSegmentPhaseMap_moment normal bound rows hβ q₀ q₁ z

#print axioms bookWPhysicalSegmentEndpointCollapse_surjective
#print axioms bookWPhysicalSegmentEndpointCollapse_continuous
#print axioms bookWPhysicalSegmentPhaseMap_left_eq_iff
#print axioms bookWPhysicalSegmentPhaseMap_right_eq_iff
#print axioms bookWPhysicalSegmentPhaseMap_middle_eq_iff
#print axioms bookWPhysicalSegmentCylinderRel_same_time
#print axioms bookWPhysicalSegmentCylinderRel_iff
#print axioms bookWPhysicalSegmentCylinderMap_bijective
#print axioms bookWPhysicalSegmentCylinderMap_continuous
#print axioms bookWPhysicalSegmentCylinderHomeo_class
#print axioms bookWPhysicalSegmentCylinderHomeo_moment
end CannasHarness.Chapter29LiteralBookWPhysicalSegmentCylinder
