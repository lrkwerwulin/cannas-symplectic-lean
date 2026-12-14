import CannasHarness.Chapter29LiteralBookWPhysicalSegmentClockConjugacy

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 590000
noncomputable section

open Set Function Topology
namespace RawChapter29LiteralBookWPhysicalSegmentClock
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
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentClockConjugacy

variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "τ" => BookWCrossSupportClock
local notation "z₀" => bookWCrossSupportClockZero
local notation "z₁" => bookWCrossSupportClockOne
local notation "k" => bookWPhysicalSegmentClockMul
local notation "A" => bookWPhysicalExactActiveSet normal bound rows
local notation "B" => bookWPhysicalSegmentMiddleActive normal bound rows
local notation "H" => bookWPhysicalRegionPhaseGroup normal rows
local notation "V" => (fun C : Set ↥rows => (K → BookAddCircle) ⧸ H C)
local notation "C" => BookWPhysicalSegmentDoubleCylinder normal bound rows
local notation "Y" => BookWPhysicalSegmentPreimage normal bound rows
local notation "p₁" => bookWPhysicalSegmentRightCollapse normal bound rows
local notation "cl" => bookWPhysicalSegmentCylinderClass normal bound rows
local notation "Φ" => bookWPhysicalSegmentCylinderHomeo normal bound rows
local notation "D" => bookWPhysicalSegmentAdvance normal bound rows
local notation "Stable" => bookWPhysicalStableAt normal bound rows
local notation "inc" => bookWPhysicalStableSegmentIntoWindow normal bound rows
local notation "Fq" => bookWPhysicalCrossDeformation normal bound rows

theorem raw_joint_clock_and_actual_value (s t : τ) :
    Continuous (fun z : τ × τ => (k z.1 z.2).val) ∧ (k s t).val = s.val * t.val :=
  ⟨continuous_subtype_val.comp bookWPhysicalSegmentClockMul_continuous,rfl⟩

omit [Fintype K] in
theorem raw_stable_has_no_far_collapse (q₀ q₁ : P) (hs : Stable q₀ q₁.val) :
    H (B q₀ q₁) = H (A q₁) ∧ Injective (p₁ q₀ q₁) := by
  have hi := bookWPhysicalStableSegment_right_injective normal bound rows q₀ q₁ hs
  exact ⟨(bookWPhysicalSegmentRightCollapse_injective_iff normal bound rows q₀ q₁).mp hi,hi⟩

theorem raw_joint_descent_preserving_phase (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁)
    (hi : Injective (p₁ q₀ q₁)) :
    ∃ f : τ × C hβ q₀ q₁ hne → C hβ q₀ q₁ hne,
      Continuous f ∧ ∀ (s t : τ) (a : V (B q₀ q₁)),
        f (s,cl hβ q₀ q₁ hne (t,a)) = cl hβ q₀ q₁ hne (k s t,a) :=
  (bookWPhysicalSegmentAdvance_exists_iff normal bound rows hβ q₀ q₁ hne).mpr
    ((bookWPhysicalSegmentRightCollapse_injective_iff normal bound rows q₀ q₁).mp hi)

theorem raw_fixed_centre_and_zero_readout (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁)
    (hi : Injective (p₁ q₀ q₁)) (s t : τ) (a : V (B q₀ q₁)) :
    D hβ q₀ q₁ hne hi s (cl hβ q₀ q₁ hne (z₀,a)) = cl hβ q₀ q₁ hne (z₀,a) ∧
      D hβ q₀ q₁ hne hi z₀ (cl hβ q₀ q₁ hne (t,a)) = cl hβ q₀ q₁ hne (z₀,a) :=
  ⟨bookWPhysicalSegmentAdvance_fixed_left normal bound rows hβ q₀ q₁ hne hi s a,
    bookWPhysicalSegmentAdvance_zero_class normal bound rows hβ q₀ q₁ hne hi t a⟩

theorem raw_all_points_clock_laws (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁)
    (hi : Injective (p₁ q₀ q₁)) (s t : τ) (x : C hβ q₀ q₁ hne) :
    D hβ q₀ q₁ hne hi z₁ x = x ∧
      D hβ q₀ q₁ hne hi s (D hβ q₀ q₁ hne hi t x) = D hβ q₀ q₁ hne hi (k s t) x :=
  ⟨bookWPhysicalSegmentAdvance_one normal bound rows hβ q₀ q₁ hne hi x,
    bookWPhysicalSegmentAdvance_assoc normal bound rows hβ q₀ q₁ hne hi s t x⟩

theorem raw_no_preserved_phase_at_intermediate_clock_of_nontrivial_far_collapse
    (hβ : Surjective β) (q₀ q₁ : P) (hne : q₀ ≠ q₁)
    (hg : H (B q₀ q₁) ≠ H (A q₁)) (s : τ) (h0 : 0 < s.val) (h1 : s.val < 1) :
    ¬ ∃ f : C hβ q₀ q₁ hne → C hβ q₀ q₁ hne, ∀ (t : τ) (a : V (B q₀ q₁)),
      f (cl hβ q₀ q₁ hne (t,a)) = cl hβ q₀ q₁ hne (k s t,a) := by
  rintro ⟨f,hf⟩
  exact hg ((bookWPhysicalSegmentRightCollapse_injective_iff normal bound rows q₀ q₁).mp
    (bookWPhysicalSegmentAdvance_injective_right_of_exists normal bound rows hβ q₀ q₁ hne s h0 h1 f hf))

theorem raw_true_cross_window_motion_on_any_cylinder_point (hβ : Surjective β) (q₀ q₁ : P)
    (hne : q₀ ≠ q₁) (hs : Stable q₀ q₁.val) (s : τ) (x : C hβ q₀ q₁ hne) :
    (Φ hβ q₀ q₁ hne
        (D hβ q₀ q₁ hne (bookWPhysicalStableSegment_right_injective normal bound rows q₀ q₁ hs) s x)).val =
      (Fq hβ q₀ s (inc hβ q₀ q₁ hs (Φ hβ q₀ q₁ hne x))).val :=
  congrArg Subtype.val
    (bookWPhysicalStableSegmentClock_conjugacy normal bound rows hβ q₀ q₁ hne hs s x)

theorem raw_actual_interpolated_physical_moment (hβ : Surjective β) (q₀ q₁ : P)
    (hne : q₀ ≠ q₁) (hi : Injective (p₁ q₀ q₁)) (s t : τ) (a : V (B q₀ q₁)) (v : K → ℝ) :
    μ hβ (Φ hβ q₀ q₁ hne (D hβ q₀ q₁ hne hi s (cl hβ q₀ q₁ hne (t,a)))).val v =
      (1-s.val*t.val) * q₀.val v + (s.val*t.val) * q₁.val v := by
  rw [bookWPhysicalSegmentAdvance_class,bookWPhysicalSegmentCylinderHomeo_moment]
  rfl

theorem raw_joint_continuity_on_actual_segment (hβ : Surjective β) (q₀ q₁ : P)
    (hs : Stable q₀ q₁.val) :
    Continuous (fun z : τ × Y hβ q₀ q₁ =>
      bookWPhysicalStableSegmentDeformation normal bound rows hβ q₀ q₁ hs z.1 z.2) :=
  bookWPhysicalStableSegmentDeformation_continuous normal bound rows hβ q₀ q₁ hs

#print axioms raw_joint_clock_and_actual_value
#print axioms raw_stable_has_no_far_collapse
#print axioms raw_joint_descent_preserving_phase
#print axioms raw_fixed_centre_and_zero_readout
#print axioms raw_all_points_clock_laws
#print axioms raw_no_preserved_phase_at_intermediate_clock_of_nontrivial_far_collapse
#print axioms raw_true_cross_window_motion_on_any_cylinder_point
#print axioms raw_actual_interpolated_physical_moment
#print axioms raw_joint_continuity_on_actual_segment
end RawChapter29LiteralBookWPhysicalSegmentClock
