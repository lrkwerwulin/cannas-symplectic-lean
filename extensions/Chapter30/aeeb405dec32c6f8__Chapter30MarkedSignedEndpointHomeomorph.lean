import CannasHarness.Chapter30MarkedReversePicardWindow
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! The true forward and reversed selected trajectories are compared
only when the first endpoint is a valid new initial point. The two
actual continuous time-one evaluations then give a native open
partial homeomorphism on the specified matching domains. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 330000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "I" => (Icc (0 : ℝ) 1)

def markedPicardTimeOne (F : X × ℝ → X) (p : X) : X :=
  markedPicardLimit F p 1

variable [CompleteSpace X]

theorem MarkedPicardBallWindow.time_one_left_inverse
    {F : X × ℝ → X} {D : Set (X × ℝ)} {p c : X} {r : ℝ}
    (W : MarkedPicardBallWindow F D c r)
    (hp : p ∈ Metric.ball c (r/2))
    (hNext : markedPicardTimeOne F p ∈ Metric.ball c (r/2)) :
    markedPicardTimeOne (markedReverseClockField F) (markedPicardTimeOne F p) = p := by
  let γ := markedPicardLimit F p
  obtain ⟨h0,_,hSol⟩ := W.limit_solves_unit (Metric.ball_subset_closedBall hp)
  have hBack : markedUnitCurveSolves (markedReverseClockField F) (markedReverseCurve γ) :=
    marked_reverse_clock_solves hSol
  have hBack0 : markedReverseCurve γ 0 = markedPicardTimeOne F p := markedReverseCurve_zero γ
  have hE := W.reverse_clock.limit_unique_actual hNext hBack hBack0
    (show (1:ℝ) ∈ I by norm_num)
  calc
    _ = markedReverseCurve γ 1 := hE
    _ = γ 0 := markedReverseCurve_one γ
    _ = p := h0

theorem MarkedPicardBallWindow.time_one_right_inverse
    {F : X × ℝ → X} {D : Set (X × ℝ)} {p c : X} {r : ℝ}
    (W : MarkedPicardBallWindow F D c r)
    (hp : p ∈ Metric.ball c (r/2))
    (hNext : markedPicardTimeOne (markedReverseClockField F) p ∈ Metric.ball c (r/2)) :
    markedPicardTimeOne F (markedPicardTimeOne (markedReverseClockField F) p) = p := by
  let ψ := markedPicardLimit (markedReverseClockField F) p
  obtain ⟨h0,_,hBack⟩ := W.reverse_clock.limit_solves_unit (Metric.ball_subset_closedBall hp)
  have hSol : markedUnitCurveSolves F (markedReverseCurve ψ) := by
    have h := marked_reverse_clock_solves hBack
    rwa [markedReverseClockField_involutive] at h
  have hSol0 : markedReverseCurve ψ 0 = markedPicardTimeOne (markedReverseClockField F) p :=
    markedReverseCurve_zero ψ
  have hE := W.limit_unique_actual hNext hSol hSol0 (show (1:ℝ) ∈ I by norm_num)
  calc
    _ = markedReverseCurve ψ 1 := hE
    _ = ψ 0 := markedReverseCurve_one ψ
    _ = p := h0

theorem MarkedPicardBallWindow.time_one_continuousOn
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} (W : MarkedPicardBallWindow F D c r)
    {S : Set X} (hS : S ⊆ Metric.closedBall c (r/2)) :
    ContinuousOn (markedPicardTimeOne F) S := by
  have hLip : LipschitzOnWith (⟨4/3,by norm_num⟩ : NNReal) (markedPicardTimeOne F) S := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro p hp q hq
    change dist (markedPicardTimeOne F p) (markedPicardTimeOne F q) ≤ (4/3:ℝ)*dist p q
    rw [dist_eq_norm,dist_eq_norm]
    exact W.limit_initial_comparison (hS hp) (hS hq) (show (1:ℝ) ∈ I by norm_num)
  exact hLip.continuousOn

/-- Literal matching source and target. No inverse is asserted for
an endpoint outside the genuine starting neighborhood S. -/
def markedPicardEndpointHomeomorph
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (W : MarkedPicardBallWindow F D c r) {S : Set X} (hS : IsOpen S)
    (hBound : S ⊆ Metric.ball c (r/2)) : OpenPartialHomeomorph X X := by
  let f := markedPicardTimeOne F
  let g := markedPicardTimeOne (markedReverseClockField F)
  let A := S ∩ f ⁻¹' S
  let B := S ∩ g ⁻¹' S
  have hClosed : S ⊆ Metric.closedBall c (r/2) := hBound.trans Metric.ball_subset_closedBall
  have hF : ContinuousOn f S := W.time_one_continuousOn hClosed
  have hG : ContinuousOn g S := W.reverse_clock.time_one_continuousOn hClosed
  have hL (p : X) (hp : p ∈ A) : g (f p) = p :=
    W.time_one_left_inverse (hBound hp.1) (hBound hp.2)
  have hR (p : X) (hp : p ∈ B) : f (g p) = p :=
    W.time_one_right_inverse (hBound hp.1) (hBound hp.2)
  refine {
    toPartialEquiv := {
      toFun := f
      invFun := g
      source := A
      target := B
      map_source' := ?_
      map_target' := ?_
      left_inv' := hL
      right_inv' := hR }
    open_source := hF.isOpen_inter_preimage hS hS
    open_target := hG.isOpen_inter_preimage hS hS
    continuousOn_toFun := hF.mono inter_subset_left
    continuousOn_invFun := hG.mono inter_subset_left }
  · intro p hp
    refine ⟨hp.2,?_⟩
    change g (f p) ∈ S
    rw [hL p hp]
    exact hp.1
  · intro p hp
    refine ⟨hp.2,?_⟩
    change f (g p) ∈ S
    rw [hR p hp]
    exact hp.1

@[simp] theorem marked_picard_endpoint_homeomorph_source
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (W : MarkedPicardBallWindow F D c r) {S : Set X} (hS : IsOpen S)
    (hBound : S ⊆ Metric.ball c (r/2)) :
    (markedPicardEndpointHomeomorph W hS hBound).source = S ∩ markedPicardTimeOne F ⁻¹' S :=
  rfl

@[simp] theorem marked_picard_endpoint_homeomorph_target
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (W : MarkedPicardBallWindow F D c r) {S : Set X} (hS : IsOpen S)
    (hBound : S ⊆ Metric.ball c (r/2)) :
    (markedPicardEndpointHomeomorph W hS hBound).target =
      S ∩ markedPicardTimeOne (markedReverseClockField F) ⁻¹' S :=
  rfl

@[simp] theorem marked_picard_endpoint_homeomorph_apply
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedPicardBallWindow F D c r) {S : Set X} (hS : IsOpen S)
    (hBound : S ⊆ Metric.ball c (r/2)) :
    markedPicardEndpointHomeomorph W hS hBound p = markedPicardTimeOne F p :=
  rfl

@[simp] theorem marked_picard_endpoint_homeomorph_symm_apply
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedPicardBallWindow F D c r) {S : Set X} (hS : IsOpen S)
    (hBound : S ⊆ Metric.ball c (r/2)) :
    (markedPicardEndpointHomeomorph W hS hBound).symm p =
      markedPicardTimeOne (markedReverseClockField F) p :=
  rfl

end Cannas.ActualCoisotropicAffine
