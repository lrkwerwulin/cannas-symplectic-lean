import CannasHarness.Chapter29LiteralBookWPhysicalSegmentCylinder

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookWPhysicalSegmentClock
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalActiveRegion
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportWindow
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportPhase
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentActive
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentCylinder

local notation "τ" => BookWCrossSupportClock
local notation "z₀" => bookWCrossSupportClockZero
local notation "z₁" => bookWCrossSupportClockOne

/-- The actual reverse clock sends a segment label t to s*t. -/
def bookWPhysicalSegmentClockMul (s t : τ) : τ :=
  ⟨s.val * t.val,mul_nonneg s.property.1 t.property.1,by
    calc
      _ ≤ 1 * t.val := mul_le_mul_of_nonneg_right s.property.2 t.property.1
      _ ≤ 1 := by rw [one_mul]; exact t.property.2⟩

local notation "κ" => bookWPhysicalSegmentClockMul

theorem bookWPhysicalSegmentClockMul_continuous :
    Continuous (fun z : τ × τ => κ z.1 z.2) :=
  ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem bookWPhysicalSegmentClockMul_left_zero (t : τ) : κ z₀ t = z₀ :=
  Subtype.ext (zero_mul t.val)

theorem bookWPhysicalSegmentClockMul_right_zero (s : τ) : κ s z₀ = z₀ :=
  Subtype.ext (mul_zero s.val)

theorem bookWPhysicalSegmentClockMul_left_one (t : τ) : κ z₁ t = t :=
  Subtype.ext (one_mul t.val)

theorem bookWPhysicalSegmentClockMul_right_one (s : τ) : κ s z₁ = s :=
  Subtype.ext (mul_one s.val)

theorem bookWPhysicalSegmentClockMul_assoc (r s t : τ) : κ r (κ s t) = κ (κ r s) t :=
  Subtype.ext (mul_assoc r.val s.val t.val).symm

variable {K F : Type} (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "mot" => bookWPhysicalCrossMoment normal bound rows
local notation "ell" => bookWPhysicalCrossPositiveTarget normal bound rows
local notation "A" => bookWPhysicalExactActiveSet normal bound rows
local notation "B" => bookWPhysicalSegmentMiddleActive normal bound rows
local notation "H" => bookWPhysicalRegionPhaseGroup normal rows
local notation "Stable" => bookWPhysicalStableAt normal bound rows
local notation "p₁" => bookWPhysicalSegmentRightCollapse normal bound rows

theorem bookWPhysicalSegmentClock_mul_moment (q₀ q₁ : P) (s t : τ) :
    mot q₀ s (ell q₀ q₁ t).val = (ell q₀ q₁ (κ s t)).val := by
  ext x
  change (1-s.val) * q₀.val x + s.val * ((1-t.val) * q₀.val x + t.val * q₁.val x) =
    (1-s.val*t.val) * q₀.val x + (s.val*t.val) * q₁.val x
  ring

/-- In the genuine stable window every far-endpoint zero is
already zero at the chosen centre, so the right phase quotient
has no further collapse. -/
theorem bookWPhysicalStableSegment_middle_eq_right (q₀ q₁ : P)
    (hs : Stable q₀ q₁.val) : B q₀ q₁ = A q₁ := by
  apply Set.Subset.antisymm Set.inter_subset_right
  intro i hi
  exact ⟨bookWPhysicalStableAt_active_subset normal bound rows q₀ q₁.val hs i hi,hi⟩

/-- This compares the genuine signed subgroup images, not the
sets of row indices. A redundant active phase can disappear
from an index set without changing this criterion. -/
theorem bookWPhysicalSegmentRightCollapse_injective_iff (q₀ q₁ : P) :
    Injective (p₁ q₀ q₁) ↔ H (B q₀ q₁) = H (A q₁) := by
  constructor
  · intro hinj
    apply le_antisymm (bookWPhysicalRegionPhaseGroup_mono normal rows Set.inter_subset_right)
    intro a ha
    apply (QuotientAddGroup.eq_zero_iff a).mp
    apply hinj
    change p₁ q₀ q₁ (QuotientAddGroup.mk' (H (B q₀ q₁)) a) = p₁ q₀ q₁ 0
    rw [map_zero]
    exact (QuotientAddGroup.eq_zero_iff a).mpr ha
  · intro h u v hEq
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (H (B q₀ q₁)) u
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (H (B q₀ q₁)) v
    change (a : _ ⧸ H (B q₀ q₁)) = b
    change (a : _ ⧸ H (A q₁)) = b at hEq
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    rw [h]
    exact QuotientAddGroup.eq_iff_sub_mem.mp hEq

theorem bookWPhysicalStableSegment_right_injective (q₀ q₁ : P)
    (hs : Stable q₀ q₁.val) : Injective (p₁ q₀ q₁) := by
  apply (bookWPhysicalSegmentRightCollapse_injective_iff normal bound rows q₀ q₁).mpr
  rw [bookWPhysicalStableSegment_middle_eq_right normal bound rows q₀ q₁ hs]

#print axioms bookWPhysicalSegmentClockMul_continuous
#print axioms bookWPhysicalSegmentClockMul_left_zero
#print axioms bookWPhysicalSegmentClockMul_right_zero
#print axioms bookWPhysicalSegmentClockMul_left_one
#print axioms bookWPhysicalSegmentClockMul_right_one
#print axioms bookWPhysicalSegmentClockMul_assoc
#print axioms bookWPhysicalSegmentClock_mul_moment
#print axioms bookWPhysicalStableSegment_middle_eq_right
#print axioms bookWPhysicalSegmentRightCollapse_injective_iff
#print axioms bookWPhysicalStableSegment_right_injective
end CannasHarness.Chapter29LiteralBookWPhysicalSegmentClock
