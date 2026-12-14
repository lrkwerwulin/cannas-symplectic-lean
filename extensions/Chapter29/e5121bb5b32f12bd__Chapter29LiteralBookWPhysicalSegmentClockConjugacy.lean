import CannasHarness.Chapter29LiteralBookWPhysicalSegmentClockDescent

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookWPhysicalSegmentClockConjugacy
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalActiveRegion
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportWindow
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportDeformation
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportPhase
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentActive
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentPhaseMap
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentCylinder

open CannasHarness.Chapter29LiteralBookWPhysicalSegmentClock
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentClockDescent

variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "T" => (K → BookAddCircle)
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "τ" => BookWCrossSupportClock
local notation "κ" => bookWPhysicalSegmentClockMul
local notation "mot" => bookWPhysicalCrossMoment normal bound rows
local notation "ell" => bookWPhysicalCrossPositiveTarget normal bound rows
local notation "B" => bookWPhysicalSegmentMiddleActive normal bound rows
local notation "H" => bookWPhysicalRegionPhaseGroup normal rows
local notation "V" => (fun C : Set ↥rows => T ⧸ H C)
local notation "m" => (fun C : Set ↥rows => QuotientAddGroup.mk' (H C))
local notation "Y" => BookWPhysicalSegmentPreimage normal bound rows
local notation "C" => BookWPhysicalSegmentDoubleCylinder normal bound rows
local notation "G" => bookWPhysicalSegmentPhaseMap normal bound rows
local notation "Φ" => bookWPhysicalSegmentCylinderHomeo normal bound rows
local notation "cl" => bookWPhysicalSegmentCylinderClass normal bound rows
local notation "Stable" => bookWPhysicalStableAt normal bound rows
local notation "U" => bookWPhysicalCrossWindow normal bound rows
local notation "Fq" => bookWPhysicalCrossDeformation normal bound rows
local notation "π₀" => bookWPhysicalCrossProject normal bound rows
local notation "Rᑫ" => bookWPhysicalCrossResidual normal bound rows
local notation "pos" => bookWPhysicalCrossPositiveInput normal bound rows

/-- The whole actual segment is in the accepted central window
under the explicit far-endpoint stable inequalities. -/
def bookWPhysicalStableSegmentIntoWindow (hβ : Surjective β) (q₀ q₁ : P)
    (hs : Stable q₀ q₁.val) (x : Y hβ q₀ q₁) : U hβ q₀ :=
  ⟨x.val,by
    obtain ⟨t,ht⟩ := x.property
    change Stable q₀ (μ hβ x.val)
    rw [← ht]
    exact bookWPhysicalCrossMoment_stable normal bound rows q₀ t q₁.val hs⟩

local notation "inc" => bookWPhysicalStableSegmentIntoWindow normal bound rows

theorem bookWPhysicalStableSegmentIntoWindow_continuous (hβ : Surjective β) (q₀ q₁ : P)
    (hs : Stable q₀ q₁.val) : Continuous (inc hβ q₀ q₁ hs) :=
  continuous_subtype_val.subtype_mk _

/-- In the original stable window the verified physical reverse
clock is literal multiplication of the segment parameter, with
the same residual phase. -/
theorem bookWPhysicalStableSegment_conjugate_representative (hβ : Surjective β) (q₀ q₁ : P)
    (hs : Stable q₀ q₁.val) (s t : τ) (u : V (B q₀ q₁)) :
    (Fq hβ q₀ s (inc hβ q₀ q₁ hs (G hβ q₀ q₁ (t,u)))).val =
      (G hβ q₀ q₁ (κ s t,u)).val := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (H (B q₀ q₁)) u
  have ht : Stable q₀ (ell q₀ q₁ t).val :=
    bookWPhysicalCrossMoment_stable normal bound rows q₀ t q₁.val hs
  have hx : inc hβ q₀ q₁ hs (G hβ q₀ q₁ (t,m (B q₀ q₁) a)) =
      Rᑫ hβ q₀ a (π₀ hβ q₀ (pos hβ q₀ (ell q₀ q₁ t) ht)) := Subtype.ext rfl
  rw [hx,bookWPhysicalCrossDeformation_on_positive_orbit normal bound rows hβ q₀ (ell q₀ q₁ t) s ht a]
  have hq : ell q₀ (ell q₀ q₁ t) s = ell q₀ q₁ (κ s t) :=
    Subtype.ext (bookWPhysicalSegmentClock_mul_moment normal bound rows q₀ q₁ s t)
  rw [hq]
  rfl

/-- Restrict the actual central-window deformation to its genuine
segment preimage. The target stays on the same actual segment. -/
def bookWPhysicalStableSegmentDeformation (hβ : Surjective β) (q₀ q₁ : P)
    (hs : Stable q₀ q₁.val) (s : τ) (x : Y hβ q₀ q₁) : Y hβ q₀ q₁ :=
  ⟨(Fq hβ q₀ s (inc hβ q₀ q₁ hs x)).val,by
    obtain ⟨t,ht⟩ := x.property
    refine ⟨κ s t,?_⟩
    rw [bookWPhysicalCrossDeformation_moment]
    change (ell q₀ q₁ (κ s t)).val = mot q₀ s (μ hβ x.val)
    rw [← ht,bookWPhysicalSegmentClock_mul_moment]⟩

local notation "M" => bookWPhysicalStableSegmentDeformation normal bound rows

theorem bookWPhysicalStableSegmentDeformation_continuous (hβ : Surjective β) (q₀ q₁ : P)
    (hs : Stable q₀ q₁.val) : Continuous (fun z : τ × Y hβ q₀ q₁ => M hβ q₀ q₁ hs z.1 z.2) := by
  apply Continuous.subtype_mk
  have h := (bookWPhysicalCrossDeformation_continuous normal bound rows hβ q₀).comp
    (continuous_fst.prodMk
      ((bookWPhysicalStableSegmentIntoWindow_continuous normal bound rows hβ q₀ q₁ hs).comp continuous_snd))
  exact continuous_subtype_val.comp h


/-- The directly descended cylinder clock, not merely a formally
transported law, is the actual restriction of the physical
central-window deformation on every original quotient point. -/
theorem bookWPhysicalStableSegmentClock_conjugacy (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁)
    (hs : Stable q₀ q₁.val) (s : τ) (x : C hβ q₀ q₁ hne) :
    Φ hβ q₀ q₁ hne
        (bookWPhysicalSegmentAdvance normal bound rows hβ q₀ q₁ hne
          (bookWPhysicalStableSegment_right_injective normal bound rows q₀ q₁ hs) s x) =
      M hβ q₀ q₁ hs s (Φ hβ q₀ q₁ hne x) := by
  obtain ⟨⟨t,v⟩,rfl⟩ := Quotient.exists_rep x
  change Φ hβ q₀ q₁ hne
        (bookWPhysicalSegmentAdvance normal bound rows hβ q₀ q₁ hne
          (bookWPhysicalStableSegment_right_injective normal bound rows q₀ q₁ hs) s
          (cl hβ q₀ q₁ hne (t,v))) =
      M hβ q₀ q₁ hs s (Φ hβ q₀ q₁ hne (cl hβ q₀ q₁ hne (t,v)))
  simp only [bookWPhysicalSegmentAdvance_class,bookWPhysicalSegmentCylinderHomeo_class]
  exact Subtype.ext
    (bookWPhysicalStableSegment_conjugate_representative normal bound rows hβ q₀ q₁ hs s t v).symm

#print axioms bookWPhysicalStableSegmentIntoWindow_continuous
#print axioms bookWPhysicalStableSegment_conjugate_representative
#print axioms bookWPhysicalStableSegmentDeformation_continuous
#print axioms bookWPhysicalStableSegmentClock_conjugacy
end CannasHarness.Chapter29LiteralBookWPhysicalSegmentClockConjugacy
