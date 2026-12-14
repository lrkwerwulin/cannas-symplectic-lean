import CannasHarness.Chapter29LiteralBookWPhysicalSegmentHausdorff
import CannasHarness.Chapter29LiteralBookWPhysicalActiveRegion
import CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportPhase

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2450000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookWPhysicalSegmentActive
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalActiveRegion
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportWindow
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportPhase
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentHausdorff

variable {K F : Type} (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "T" => (K → BookAddCircle)
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "n" => bookWPhysicalNormalRow normal rows
local notation "H" => bookWPhysicalRegionPhaseGroup normal rows
local notation "τ" => BookWCrossSupportClock
local notation "ell" => bookWPhysicalCrossPositiveTarget normal bound rows

def bookWPhysicalExactActiveSet (q : P) : Set D :=
  {i | q.val (n i) = bound i.val}

local notation "A" => bookWPhysicalExactActiveSet normal bound rows

theorem bookWPhysicalExactActiveSet_pattern (q : P) :
    bookWPhysicalActivePattern normal bound rows (A q) q.val :=
  fun _ => Iff.rfl

/-- The actual retained rows which are active throughout the open
segment. Endpoint stabilizers are constructed from their own rows. -/
def bookWPhysicalSegmentMiddleActive (q₀ q₁ : P) : Set D := A q₀ ∩ A q₁

local notation "B" => bookWPhysicalSegmentMiddleActive normal bound rows

theorem bookWPhysicalSegmentLabel_zero (q₀ q₁ : P) :
    ell q₀ q₁ bookWCrossSupportClockZero = q₀ :=
  Subtype.ext (bookWPhysicalCrossMoment_zero normal bound rows q₀ q₁.val)

theorem bookWPhysicalSegmentLabel_one (q₀ q₁ : P) :
    ell q₀ q₁ bookWCrossSupportClockOne = q₁ :=
  Subtype.ext (bookWPhysicalCrossMoment_one normal bound rows q₀ q₁.val)

theorem bookWPhysicalSegmentLabel_injective (q₀ q₁ : P) (hne : q₀ ≠ q₁) :
    Injective (ell q₀ q₁) := by
  have hsep : ∃ u : K → ℝ, q₀.val u ≠ q₁.val u := by
    by_contra h
    apply hne
    apply Subtype.ext
    ext u
    by_contra hu
    exact h ⟨u,hu⟩
  obtain ⟨u,hu⟩ := hsep
  intro s t h
  have he := congrArg (fun q : P => q.val u) h
  change (1 - s.val) * q₀.val u + s.val * q₁.val u =
    (1 - t.val) * q₀.val u + t.val * q₁.val u at he
  have hm : (s.val - t.val) * (q₁.val u - q₀.val u) = 0 := by
    calc
      _ = ((1 - s.val) * q₀.val u + s.val * q₁.val u) -
            ((1 - t.val) * q₀.val u + t.val * q₁.val u) := by ring
      _ = 0 := sub_eq_zero.mpr he
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hu.symm)))

theorem bookWPhysicalSegmentMiddleActive_subset (q₀ q₁ : P) (t : τ) :
    B q₀ q₁ ⊆ A (ell q₀ q₁ t) := by
  rintro i ⟨h₀,h₁⟩
  change q₀.val (n i) = bound i.val at h₀
  change q₁.val (n i) = bound i.val at h₁
  apply Eq.symm
  apply sub_eq_zero.mp
  change bound i.val - bookWPhysicalCrossMoment normal bound rows q₀ t q₁.val (n i) = 0
  rw [bookWPhysicalCrossMoment_slack,h₀,h₁,sub_self,mul_zero,mul_zero,add_zero]

theorem bookWPhysicalSegmentActive_middle (q₀ q₁ : P) (t : τ) (h₀ : 0 < t.val) (h₁ : t.val < 1) :
    A (ell q₀ q₁ t) = B q₀ q₁ := by
  apply Subset.antisymm _ (bookWPhysicalSegmentMiddleActive_subset normal bound rows q₀ q₁ t)
  intro i hi
  have hp : (1 - t.val) * (bound i.val - q₀.val (n i)) +
      t.val * (bound i.val - q₁.val (n i)) = 0 := by
    rw [← bookWPhysicalCrossMoment_slack normal bound rows q₀ t q₁.val i]
    exact sub_eq_zero.mpr hi.symm
  have hs := (add_eq_zero_iff_of_nonneg
    (mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr (q₀.property i)))
    (mul_nonneg t.property.1 (sub_nonneg.mpr (q₁.property i)))).mp hp
  exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp hs.1).resolve_left
    (sub_ne_zero.mpr (ne_of_gt h₁)))).symm,
    (sub_eq_zero.mp ((mul_eq_zero.mp hs.2).resolve_left h₀.ne')).symm⟩

theorem bookWPhysicalRegionPhaseGroup_mono {A₀ A₁ : Set D} (h : A₀ ⊆ A₁) :
    H A₀ ≤ H A₁ := by
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨u,fun i hi => hu i (fun h₀ => hi (h h₀)),rfl⟩

local notation "V" => (fun C : Set D => T ⧸ H C)
local notation "m" => (fun C : Set D => QuotientAddGroup.mk' (H C))

/-- The actual quotient map which forgets precisely the newly
collapsing signed phases. -/
def bookWPhysicalPhaseCollapse {A₀ A₁ : Set D} (h : A₀ ⊆ A₁) : V A₀ →+ V A₁ :=
  QuotientAddGroup.map (H A₀) (H A₁) (AddMonoidHom.id T)
    (fun _ hx => bookWPhysicalRegionPhaseGroup_mono normal rows h hx)

local notation "c" => bookWPhysicalPhaseCollapse normal rows

theorem bookWPhysicalPhaseCollapse_mk {A₀ A₁ : Set D} (h : A₀ ⊆ A₁) (a : T) :
    c h (m A₀ a) = m A₁ a := rfl

theorem bookWPhysicalPhaseCollapse_continuous {A₀ A₁ : Set D} (h : A₀ ⊆ A₁) :
    Continuous (c h) := by
  apply (QuotientAddGroup.isOpenQuotientMap_mk (N := H A₀)).isQuotientMap.continuous_iff.mpr
  exact (QuotientAddGroup.isOpenQuotientMap_mk (N := H A₁)).continuous

theorem bookWPhysicalPhaseQuotient_compact (A₀ : Set D) : CompactSpace (V A₀) := by
  letI := bookWPhysicalPhase_compact
  have h := QuotientAddGroup.isOpenQuotientMap_mk (N := H A₀)
  exact h.surjective.compactSpace h.continuous

#print axioms bookWPhysicalExactActiveSet_pattern
#print axioms bookWPhysicalSegmentLabel_zero
#print axioms bookWPhysicalSegmentLabel_one
#print axioms bookWPhysicalSegmentLabel_injective
#print axioms bookWPhysicalSegmentMiddleActive_subset
#print axioms bookWPhysicalSegmentActive_middle
#print axioms bookWPhysicalRegionPhaseGroup_mono
#print axioms bookWPhysicalPhaseCollapse_mk
#print axioms bookWPhysicalPhaseCollapse_continuous
#print axioms bookWPhysicalPhaseQuotient_compact
end CannasHarness.Chapter29LiteralBookWPhysicalSegmentActive
