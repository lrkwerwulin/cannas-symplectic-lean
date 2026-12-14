import CannasHarness.Chapter28ActualIntegerPhaseFiniteFibers

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Module
namespace CannasHarness.Chapter28ActualUnmarkedFullLineRealPhase
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualIntegerPhaseFiniteFibers

variable {N : Type} [Fintype N]
local notation "G" => (N → Circle)

/-- The actual linear part of the whole period lift of H. -/
abbrev ActualUnmarkedFullLine (H : Subgroup G) :=
  fullRealLineSpace (actualTorusClosedLift H)

/-- Periodize the actual ambient coordinates, with membership
provided by the entire real line of the very same subgroup. -/
def actualUnmarkedFullLinePeriod (H : Subgroup G) (w : ActualUnmarkedFullLine H) : H :=
  ⟨actualTorusPeriodization w.val,by
    have h := (mem_fullRealLineSpace (actualTorusClosedLift H) w.val).mp w.property (1 : ℝ)
    change actualTorusPeriodization ((1 : ℝ) • w.val) ∈ H at h
    simpa only [one_smul] using h⟩

theorem actualUnmarkedFullLinePeriod_val
    (H : Subgroup G) (w : ActualUnmarkedFullLine H) :
    (actualUnmarkedFullLinePeriod H w).val = actualTorusPeriodization w.val := rfl

theorem actualUnmarkedFullLinePeriod_eq_one_iff
    (H : Subgroup G) (w : ActualUnmarkedFullLine H) :
    actualUnmarkedFullLinePeriod H w = 1 ↔ actualTorusPeriodization w.val = 1 := by
  constructor
  · intro h
    exact congrArg (fun z : H ↦ z.val) h
  · intro h
    apply Subtype.ext
    exact h

variable {I : Type} [Fintype I]
local notation "T" => (I → Circle)

/-- The unaltered real extension of genuine phase columns lands in
the actual subgroup's full real line space. Whole-line membership
is derived by the true period-one formula, at every real scale. -/
theorem actualUnmarkedLinePhase_real_mem
    (H : Subgroup G) (a : I → N → ℤ) (f : T →* H)
    (he : ∀ t : T, (f t).val = actualIntegerArrayMonomial a t) (x : I → ℝ) :
    actualIntegerArrayRealMap a x ∈ ActualUnmarkedFullLine H := by
  apply (mem_fullRealLineSpace (actualTorusClosedLift H) _).mpr
  intro t
  change actualTorusPeriodization (t • actualIntegerArrayRealMap a x) ∈ H
  rw [← map_smul,← actualIntegerArrayMonomial_periodization,← he]
  exact (f _).property

/-- An independently spanned actual finite phase of the correct
real rank gives a REAL equivalence, not an integral basis claim. -/
def actualUnmarkedLinePhaseEquiv
    (H : Subgroup G) (a : I → N → ℤ) (f : T →* H)
    (he : ∀ t : T, (f t).val = actualIntegerArrayMonomial a t)
    (hInd : LinearIndependent ℝ (fun i ↦ realIntegerLatticePoint (a i)))
    (hDim : Fintype.card I = finrank ℝ (ActualUnmarkedFullLine H)) :
    (I → ℝ) ≃ₗ[ℝ] ActualUnmarkedFullLine H := by
  let D := (actualIntegerArrayRealMap a).codRestrict (ActualUnmarkedFullLine H)
    (actualUnmarkedLinePhase_real_mem H a f he)
  have hi : Injective D := by
    intro x y h
    exact hInd.fintypeLinearCombination_injective (congrArg Subtype.val h)
  have hd : finrank ℝ (I → ℝ) = finrank ℝ (ActualUnmarkedFullLine H) := by simpa using hDim
  exact LinearEquiv.ofBijective D ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

theorem actualUnmarkedLinePhaseEquiv_val
    (H : Subgroup G) (a : I → N → ℤ) (f : T →* H)
    (he : ∀ t : T, (f t).val = actualIntegerArrayMonomial a t)
    (hi : LinearIndependent ℝ (fun i ↦ realIntegerLatticePoint (a i)))
    (hd : Fintype.card I = finrank ℝ (ActualUnmarkedFullLine H)) (x : I → ℝ) :
    (actualUnmarkedLinePhaseEquiv H a f he hi hd x).val = actualIntegerArrayRealMap a x := rfl

theorem actualUnmarkedLinePhaseEquiv_period
    (H : Subgroup G) (a : I → N → ℤ) (f : T →* H)
    (he : ∀ t : T, (f t).val = actualIntegerArrayMonomial a t)
    (hi : LinearIndependent ℝ (fun i ↦ realIntegerLatticePoint (a i)))
    (hd : Fintype.card I = finrank ℝ (ActualUnmarkedFullLine H)) (x : I → ℝ) :
    actualUnmarkedFullLinePeriod H (actualUnmarkedLinePhaseEquiv H a f he hi hd x) =
      f (actualTorusPeriodization x) := by
  apply Subtype.ext
  rw [actualUnmarkedFullLinePeriod_val,actualUnmarkedLinePhaseEquiv_val,he,
    actualIntegerArrayMonomial_periodization]

#print axioms actualUnmarkedFullLinePeriod_eq_one_iff
#print axioms actualUnmarkedLinePhase_real_mem
#print axioms actualUnmarkedLinePhaseEquiv_val
#print axioms actualUnmarkedLinePhaseEquiv_period
end CannasHarness.Chapter28ActualUnmarkedFullLineRealPhase
