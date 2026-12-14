import CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportPhase

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2450000
noncomputable section

open Set Function Topology
namespace CannasHarness.RawChapter29LiteralBookWPhysicalCrossSupport
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalResidualAction
open CannasHarness.Chapter29LiteralBookWPhysicalOpenProjection
open CannasHarness.Chapter29LiteralBookWPhysicalMovingMoment
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportWindow
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportRadius
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportLevel
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportDeformation
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportPhase

variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "T" => (K → BookAddCircle)
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "n" => bookWPhysicalNormalRow normal rows
local notation "πw" => bookWPhysicalProject normal bound rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "τ" => BookWCrossSupportClock
local notation "m" => bookWPhysicalCrossMoment normal bound rows
local notation "U" => bookWPhysicalCrossWindow normal bound rows
local notation "Z₀" => BookWPhysicalCrossWindowLevel normal bound rows
local notation "π₀" => bookWPhysicalCrossProject normal bound rows
local notation "L" => bookWPhysicalCrossLevel normal bound rows
local notation "Fq" => bookWPhysicalCrossDeformation normal bound rows
local notation "Rᑫ" => bookWPhysicalCrossResidual normal bound rows
local notation "Y" => BookWPhysicalMomentFibre normal bound rows
local notation "σ" => bookWPhysicalPositiveLevel normal bound rows
local notation "res" => bookWPhysicalResidualRotation normal bound rows

theorem raw_actual_open_window_contains_original_centre (hβ : Surjective β) (q₀ : P) (x : Q)
    (hx : μ hβ x = q₀.val) : IsOpen (U hβ q₀) ∧ x ∈ U hβ q₀ :=
  ⟨bookWPhysicalCrossWindow_isOpen normal bound rows hβ q₀,
    bookWPhysicalCrossWindow_contains_central_fibre normal bound rows hβ q₀ x hx⟩

theorem raw_original_zero_slots_scale_by_sqrt (hβ : Surjective β) (q₀ : P) (t : τ)
    (w : Z₀ hβ q₀) (i : D) (hi : q₀.val (n i) = bound i.val) :
    (L hβ q₀ t w).val.val i = (Real.sqrt t.val : ℂ) * w.val.val i :=
  bookWPhysicalCrossRaw_active_formula normal bound rows hβ q₀ t w i hi

theorem raw_original_physical_pi_readout (hβ : Surjective β) (q₀ : P) (t : τ)
    (w : Z₀ hβ q₀) (i : D) :
    bound i.val - Real.pi * Complex.normSq ((L hβ q₀ t w).val.val i) =
      m q₀ t (μ hβ (πw w.val)) (n i) :=
  bookWPhysicalCrossRaw_physical_row normal bound rows hβ q₀ t w i

theorem raw_actual_quotient_cross_support_moment (hβ : Surjective β) (q₀ : P) (t : τ)
    (x : U hβ q₀) :
    μ hβ (Fq hβ q₀ t x).val = (1 - t.val) • q₀.val + t.val • μ hβ x.val :=
  bookWPhysicalCrossDeformation_moment normal bound rows hβ q₀ t x

theorem raw_actual_reverse_clock_strong_retraction (hβ : Surjective β) (q₀ : P) :
    ∃ g : τ × U hβ q₀ → U hβ q₀, Continuous g ∧
      (∀ x : U hβ q₀, g (bookWCrossSupportClockOne,x) = x) ∧
      (∀ x : U hβ q₀, μ hβ (g (bookWCrossSupportClockZero,x)).val = q₀.val) ∧
      (∀ (t : τ) (x : U hβ q₀), μ hβ x.val = q₀.val → g (t,x) = x) :=
  ⟨fun z => Fq hβ q₀ z.1 z.2,bookWPhysicalCrossDeformation_continuous normal bound rows hβ q₀,
    bookWPhysicalCrossDeformation_one normal bound rows hβ q₀,
    bookWPhysicalCrossDeformation_zero_moment normal bound rows hβ q₀,
    bookWPhysicalCrossDeformation_fixed normal bound rows hβ q₀⟩

theorem raw_actual_support_at_positive_clock (hβ : Surjective β) (q₀ : P) (t : τ)
    (ht : 0 < t.val) (x : U hβ q₀) (i : D) :
    μ hβ (Fq hβ q₀ t x).val (n i) = bound i.val ↔ μ hβ x.val (n i) = bound i.val :=
  bookWPhysicalCrossDeformation_active_positive_time_iff normal bound rows hβ q₀ t ht x i

theorem raw_actual_central_fibre_retract_is_identity (hβ : Surjective β) (q₀ : P)
    (x : Y hβ q₀.val) :
    bookWPhysicalCrossRetract normal bound rows hβ q₀
      (bookWPhysicalCrossIncludeCentre normal bound rows hβ q₀ x) = x :=
  bookWPhysicalCrossRetract_centre normal bound rows hβ q₀ x

theorem raw_actual_cross_support_residual_equivariance (hβ : Surjective β) (q₀ : P) (t : τ)
    (a : T) (x : U hβ q₀) :
    Fq hβ q₀ t (Rᑫ hβ q₀ a x) = Rᑫ hβ q₀ a (Fq hβ q₀ t x) :=
  bookWPhysicalCrossDeformation_equivariant normal bound rows hβ q₀ t a x

theorem raw_actual_positive_origin_same_phase (hβ : Surjective β) (q₀ q : P) (t : τ)
    (hq : bookWPhysicalStableAt normal bound rows q₀ q.val) (a : T) :
    (Fq hβ q₀ t (Rᑫ hβ q₀ a
      (π₀ hβ q₀ (bookWPhysicalCrossPositiveInput normal bound rows hβ q₀ q hq)))).val =
      res hβ a (πw (σ (bookWPhysicalCrossPositiveTarget normal bound rows q₀ q t))) :=
  bookWPhysicalCrossDeformation_on_positive_orbit normal bound rows hβ q₀ q t hq a

#print axioms raw_actual_open_window_contains_original_centre
#print axioms raw_original_zero_slots_scale_by_sqrt
#print axioms raw_original_physical_pi_readout
#print axioms raw_actual_quotient_cross_support_moment
#print axioms raw_actual_reverse_clock_strong_retraction
#print axioms raw_actual_support_at_positive_clock
#print axioms raw_actual_central_fibre_retract_is_identity
#print axioms raw_actual_cross_support_residual_equivariance
#print axioms raw_actual_positive_origin_same_phase
end CannasHarness.RawChapter29LiteralBookWPhysicalCrossSupport
