import CannasHarness.Chapter30MarkedNonfixedOrbitSmoothClock

/-! Reverse the actual selected curves on the closed unit clock.
The two initial points can lie in different verified windows;
only their genuine solutions and uniqueness are used. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "I" => (Icc (0 : ℝ) 1)

theorem marked_orbit_assembled_forward_reversal
    {F Fb : X × ℝ → X} {D Db : Set (X × ℝ)} {p : X}
    (hRev : Fb = markedReverseClockField F)
    (H : MarkedOrbitSelectedCurve F D p)
    (Hb : MarkedOrbitSelectedCurve Fb Db (markedPicardTimeOne F p)) :
    EqOn (markedPicardLimit Fb (markedPicardTimeOne F p))
      (markedReverseCurve (markedPicardLimit F p)) I := by
  apply Hb.unique
  · rw [hRev]
    exact marked_reverse_clock_solves H.solves
  · exact markedReverseCurve_zero _

theorem marked_orbit_assembled_backwards_reversal
    {F Fb : X × ℝ → X} {D Db : Set (X × ℝ)} {q : X}
    (hRev : Fb = markedReverseClockField F)
    (Hb : MarkedOrbitSelectedCurve Fb Db q)
    (H : MarkedOrbitSelectedCurve F D (markedPicardTimeOne Fb q)) :
    EqOn (markedPicardLimit F (markedPicardTimeOne Fb q))
      (markedReverseCurve (markedPicardLimit Fb q)) I := by
  have hRev' : F = markedReverseClockField Fb := by
    rw [hRev,markedReverseClockField_involutive]
  exact marked_orbit_assembled_forward_reversal hRev' Hb H

theorem marked_orbit_assembled_left_inverse
    {F Fb : X × ℝ → X} {D Db : Set (X × ℝ)} {p : X}
    (hRev : Fb = markedReverseClockField F)
    (H : MarkedOrbitSelectedCurve F D p)
    (Hb : MarkedOrbitSelectedCurve Fb Db (markedPicardTimeOne F p)) :
    markedPicardTimeOne Fb (markedPicardTimeOne F p) = p := by
  have h1 : (1:ℝ) ∈ I := by norm_num
  exact (marked_orbit_assembled_forward_reversal hRev H Hb h1).trans
    ((markedReverseCurve_one _).trans H.initial)

theorem marked_orbit_assembled_right_inverse
    {F Fb : X × ℝ → X} {D Db : Set (X × ℝ)} {q : X}
    (hRev : Fb = markedReverseClockField F)
    (Hb : MarkedOrbitSelectedCurve Fb Db q)
    (H : MarkedOrbitSelectedCurve F D (markedPicardTimeOne Fb q)) :
    markedPicardTimeOne F (markedPicardTimeOne Fb q) = q := by
  have h1 : (1:ℝ) ∈ I := by norm_num
  exact (marked_orbit_assembled_backwards_reversal hRev Hb H h1).trans
    ((markedReverseCurve_one _).trans Hb.initial)

def markedOrbitMatchingDomain (S : Set X) (F : X × ℝ → X) : Set X :=
  S ∩ markedPicardTimeOne F ⁻¹' S

/-- Use the same initial open S in both clock signs, and restrict
each side to those points whose true endpoint lands back in S. -/
def markedAssembledSignedTimeOneHomeomorph
    {F Fb : X × ℝ → X} {D Db : Set (X × ℝ)} {S : Set X}
    (hRev : Fb = markedReverseClockField F) (hS : IsOpen S)
    (hF : ContinuousOn (markedPicardTimeOne F) S)
    (hFb : ContinuousOn (markedPicardTimeOne Fb) S)
    (hCurves : ∀ p ∈ S, MarkedOrbitSelectedCurve F D p ∧ MarkedOrbitSelectedCurve Fb Db p) :
    OpenPartialHomeomorph X X := by
  let f := markedPicardTimeOne F
  let b := markedPicardTimeOne Fb
  let U := markedOrbitMatchingDomain S F
  let V := markedOrbitMatchingDomain S Fb
  have hL (p : X) (hp : p ∈ U) : b (f p) = p :=
    marked_orbit_assembled_left_inverse hRev (hCurves p hp.1).1 (hCurves (f p) hp.2).2
  have hR (q : X) (hq : q ∈ V) : f (b q) = q :=
    marked_orbit_assembled_right_inverse hRev (hCurves q hq.1).2 (hCurves (b q) hq.2).1
  refine {
    toPartialEquiv := {
      toFun := f
      invFun := b
      source := U
      target := V
      map_source' := ?_
      map_target' := ?_
      left_inv' := hL
      right_inv' := hR }
    open_source := hF.isOpen_inter_preimage hS hS
    open_target := hFb.isOpen_inter_preimage hS hS
    continuousOn_toFun := hF.mono inter_subset_left
    continuousOn_invFun := hFb.mono inter_subset_left }
  · intro p hp
    refine ⟨hp.2,?_⟩
    change b (f p) ∈ S
    rw [hL p hp]
    exact hp.1
  · intro q hq
    refine ⟨hq.2,?_⟩
    change f (b q) ∈ S
    rw [hR q hq]
    exact hq.1

theorem marked_assembled_signed_time_one_literal_data
    {F Fb : X × ℝ → X} {D Db : Set (X × ℝ)} {S : Set X}
    (hRev : Fb = markedReverseClockField F) (hS : IsOpen S)
    (hF : ContinuousOn (markedPicardTimeOne F) S)
    (hFb : ContinuousOn (markedPicardTimeOne Fb) S)
    (hCurves : ∀ p ∈ S, MarkedOrbitSelectedCurve F D p ∧ MarkedOrbitSelectedCurve Fb Db p) :
    let e := markedAssembledSignedTimeOneHomeomorph hRev hS hF hFb hCurves
    e.source = S ∩ markedPicardTimeOne F ⁻¹' S ∧
    e.target = S ∩ markedPicardTimeOne Fb ⁻¹' S ∧
    (e : X → X) = markedPicardTimeOne F ∧ (e.symm : X → X) = markedPicardTimeOne Fb :=
  ⟨rfl,rfl,rfl,rfl⟩

end Cannas.ActualCoisotropicAffine
