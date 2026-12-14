import CannasHarness.Chapter29LiteralBookWPhysicalSegmentCylinder

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
noncomputable section

open Set Function Topology
namespace CannasHarness.RawChapter29LiteralBookWPhysicalSegmentCylinderCore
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
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentCylinder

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
local notation "Y" => BookWPhysicalSegmentPreimage normal bound rows
local notation "G" => bookWPhysicalSegmentPhaseMap normal bound rows
local notation "C" => BookWPhysicalSegmentDoubleCylinder normal bound rows
local notation "Φ" => bookWPhysicalSegmentCylinderHomeo normal bound rows
local notation "cl" => bookWPhysicalSegmentCylinderClass normal bound rows
local notation "p₀" => bookWPhysicalSegmentLeftCollapse normal bound rows
local notation "p₁" => bookWPhysicalSegmentRightCollapse normal bound rows
local notation "Stable" => bookWPhysicalStableAt normal bound rows

omit [Fintype K] in
theorem raw_actual_author_quotient_Hausdorff : T2Space Q :=
  bookWPhysicalQuotient_t2 normal bound rows

omit [Fintype K] in
theorem raw_actual_middle_support_is_intersection (q₀ q₁ : P) (t : τ)
    (h₀ : 0 < t.val) (h₁ : t.val < 1) :
    A (ell q₀ q₁ t) = A q₀ ∩ A q₁ :=
  bookWPhysicalSegmentActive_middle normal bound rows q₀ q₁ t h₀ h₁

omit [Fintype K] in
theorem raw_two_actual_endpoint_phase_projections (q₀ q₁ : P) :
    Surjective (p₀ q₀ q₁) ∧ Surjective (p₁ q₀ q₁) :=
  bookWPhysicalSegmentEndpointCollapse_surjective normal bound rows q₀ q₁

theorem raw_exact_actual_left_endpoint_fibres (hβ : Surjective β) (q₀ q₁ : P) (u v : V (B q₀ q₁)) :
    G hβ q₀ q₁ (z₀,u) = G hβ q₀ q₁ (z₀,v) ↔ p₀ q₀ q₁ u = p₀ q₀ q₁ v :=
  bookWPhysicalSegmentPhaseMap_left_eq_iff normal bound rows hβ q₀ q₁ u v

theorem raw_exact_actual_right_endpoint_fibres (hβ : Surjective β) (q₀ q₁ : P) (u v : V (B q₀ q₁)) :
    G hβ q₀ q₁ (z₁,u) = G hβ q₀ q₁ (z₁,v) ↔ p₁ q₀ q₁ u = p₁ q₀ q₁ v :=
  bookWPhysicalSegmentPhaseMap_right_eq_iff normal bound rows hβ q₀ q₁ u v

theorem raw_no_extra_middle_collapse (hβ : Surjective β) (q₀ q₁ : P) (t : τ)
    (h₀ : 0 < t.val) (h₁ : t.val < 1) (u v : V (B q₀ q₁)) :
    G hβ q₀ q₁ (t,u) = G hβ q₀ q₁ (t,v) ↔ u = v :=
  bookWPhysicalSegmentPhaseMap_middle_eq_iff normal bound rows hβ q₀ q₁ t h₀ h₁ u v

theorem raw_actual_two_ended_mapping_cylinder (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁) :
    ∃ e : C hβ q₀ q₁ hne ≃ₜ Y hβ q₀ q₁, ∀ z : τ × V (B q₀ q₁),
      μ hβ (e (cl hβ q₀ q₁ hne z)).val = (ell q₀ q₁ z.1).val :=
  ⟨Φ hβ q₀ q₁ hne,bookWPhysicalSegmentCylinderHomeo_moment normal bound rows hβ q₀ q₁ hne⟩

theorem raw_actual_distinct_time_classes (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁)
    (s t : τ) (u v : V (B q₀ q₁)) :
    Φ hβ q₀ q₁ hne (cl hβ q₀ q₁ hne (s,u)) =
      Φ hβ q₀ q₁ hne (cl hβ q₀ q₁ hne (t,v)) → s = t := by
  intro h
  have hm := congrArg (fun x : Y hβ q₀ q₁ => μ hβ x.val) h
  rw [bookWPhysicalSegmentCylinderHomeo_moment,bookWPhysicalSegmentCylinderHomeo_moment] at hm
  exact (bookWPhysicalSegmentLabel_injective normal bound rows q₀ q₁ hne) (Subtype.ext hm)

theorem raw_actual_segment_preimage_compact (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁) :
    CompactSpace (Y hβ q₀ q₁) := by
  letI : CompactSpace τ := isCompact_iff_compactSpace.mp isCompact_Icc
  letI := bookWPhysicalPhaseQuotient_compact normal rows (B q₀ q₁)
  exact (Φ hβ q₀ q₁ hne).surjective.compactSpace (Φ hβ q₀ q₁ hne).continuous

#print axioms raw_actual_author_quotient_Hausdorff
#print axioms raw_actual_middle_support_is_intersection
#print axioms raw_two_actual_endpoint_phase_projections
#print axioms raw_exact_actual_left_endpoint_fibres
#print axioms raw_exact_actual_right_endpoint_fibres
#print axioms raw_no_extra_middle_collapse
#print axioms raw_actual_two_ended_mapping_cylinder
#print axioms raw_actual_distinct_time_classes
#print axioms raw_actual_segment_preimage_compact
end CannasHarness.RawChapter29LiteralBookWPhysicalSegmentCylinderCore
