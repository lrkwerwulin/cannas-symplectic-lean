import CannasHarness.Chapter29LiteralBookSphereEquatorClutchingRealPaths
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.LocallyConstant.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1850000
noncomputable section

open Set Function Topology
open scoped unitInterval
namespace CannasHarness.Chapter29LiteralBookSphereEquatorClutchingLiftEndpoints
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSphereEquatorClutchingRealPaths

/-- Every actual continuous real lift of the true equatorial coefficient
loop differs from the signed original clock by a single integer, not
a pointwise choice which could jump between periods. -/
theorem bookAuthorEquatorClutchingLift_constantShift (b : Bool) (l : I → ℝ)
    (hl : BookAuthorEquatorContinuousRealLift b l) :
    ∃ n : ℤ, ∀ t : I, l t = bookAuthorEquatorCanonicalRealLift b t + (n : ℝ) := by
  have hc (t : I) : P (l t) = P (bookAuthorEquatorCanonicalRealLift b t) :=
    congrArg (Subtype.val : BookUnitPhase → ℂ)
      ((hl.2 t).trans (bookAuthorEquatorCanonicalRealLift_projects b t).symm)
  have hinteger (t : I) :
      ∃ n : ℤ, l t = bookAuthorEquatorCanonicalRealLift b t + (n : ℝ) :=
    (phaseClock_eq_iff_int _ _).mp (hc t)
  let shift (t : I) : ℤ := Classical.choose (hinteger t)
  have hs (t : I) : l t = bookAuthorEquatorCanonicalRealLift b t + (shift t : ℝ) :=
    Classical.choose_spec (hinteger t)
  have hC : Continuous ((fun n : ℤ => (n : ℝ)) ∘ shift) :=
    (hl.1.sub (bookAuthorEquatorCanonicalRealLift_continuous b)).congr fun t => by
      change l t - bookAuthorEquatorCanonicalRealLift b t = (shift t : ℝ)
      rw [hs t]
      ring
  have hsc : Continuous shift := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 hC
  have hsl : IsLocallyConstant shift := (IsLocallyConstant.iff_continuous shift).2 hsc
  refine ⟨shift 0,fun t => (hs t).trans ?_⟩
  exact congrArg (fun n : ℤ => bookAuthorEquatorCanonicalRealLift b t + (n : ℝ))
    (hsl.apply_eq_of_preconnectedSpace t 0)

theorem bookAuthorEquatorClutchingLift_translate (b : Bool) (n : ℤ) :
    BookAuthorEquatorContinuousRealLift b (fun t => bookAuthorEquatorCanonicalRealLift b t + (n : ℝ)) := by
  refine ⟨(bookAuthorEquatorCanonicalRealLift_continuous b).add continuous_const,?_⟩
  intro t
  have h : bookSpherePeriodPhase (bookAuthorEquatorCanonicalRealLift b t + (n : ℝ)) =
      bookSpherePeriodPhase (bookAuthorEquatorCanonicalRealLift b t) :=
    Subtype.ext ((phaseClock_eq_iff_int _ _).mpr ⟨n,rfl⟩)
  exact h.trans (bookAuthorEquatorCanonicalRealLift_projects b t)

theorem bookAuthorEquatorClutchingLift_iff_integerTranslate (b : Bool) (l : I → ℝ) :
    BookAuthorEquatorContinuousRealLift b l ↔
      ∃ n : ℤ, l = fun t => bookAuthorEquatorCanonicalRealLift b t + (n : ℝ) := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := bookAuthorEquatorClutchingLift_constantShift b l h
    exact ⟨n,funext hn⟩
  · rintro ⟨n,rfl⟩
    exact bookAuthorEquatorClutchingLift_translate b n

theorem bookAuthorEquatorClutchingLift_normalized_unique (b : Bool) (l : I → ℝ)
    (hl : BookAuthorEquatorContinuousRealLift b l) (h0 : l 0 = 0) :
    l = bookAuthorEquatorCanonicalRealLift b := by
  obtain ⟨n,hn⟩ := bookAuthorEquatorClutchingLift_constantShift b l hl
  have H := hn 0
  rw [h0,bookAuthorEquatorCanonicalRealLift_zero,zero_add] at H
  funext t
  rw [hn t,← H,add_zero]

theorem bookAuthorEquatorClutchingLift_existsUnique_normalized (b : Bool) :
    ∃! l : I → ℝ, BookAuthorEquatorContinuousRealLift b l ∧ l 0 = 0 :=
  ⟨bookAuthorEquatorCanonicalRealLift b,
    ⟨bookAuthorEquatorCanonicalRealLift_is_lift b,bookAuthorEquatorCanonicalRealLift_zero b⟩,
    fun l h => bookAuthorEquatorClutchingLift_normalized_unique b l h.1 h.2⟩

/-- The literal unit-clock endpoint displacement for any continuous
real lift. This statement is independent of the initial lift phase. -/
theorem bookAuthorEquatorClutchingLift_endpoint_displacement (b : Bool) (l : I → ℝ)
    (hl : BookAuthorEquatorContinuousRealLift b l) :
    l 1 - l 0 = (if b then -1 else 1 : ℝ) := by
  obtain ⟨n,hn⟩ := bookAuthorEquatorClutchingLift_constantShift b l hl
  rw [hn 1,hn 0,bookAuthorEquatorCanonicalRealLift_one,
    bookAuthorEquatorCanonicalRealLift_zero,zero_add,add_sub_cancel_right]

#print axioms bookAuthorEquatorClutchingLift_constantShift
#print axioms bookAuthorEquatorClutchingLift_translate
#print axioms bookAuthorEquatorClutchingLift_iff_integerTranslate
#print axioms bookAuthorEquatorClutchingLift_normalized_unique
#print axioms bookAuthorEquatorClutchingLift_existsUnique_normalized
#print axioms bookAuthorEquatorClutchingLift_endpoint_displacement
end CannasHarness.Chapter29LiteralBookSphereEquatorClutchingLiftEndpoints
