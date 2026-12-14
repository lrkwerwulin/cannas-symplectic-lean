import CannasHarness.Chapter30MarkedActualSignedJointOperatorDerivative

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 3000
set_option maxHeartbeats 420000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set

local notation "I" => (Icc (0 : ℝ) 1)
local notation "J" => (Ioo (0 : ℝ) 1)
local notation "K" => (Icc (-1 : ℝ) 2)
local notation "P" => markedSelectedVariationalOperator
local notation "Q" => markedSelectedSecondVariationalOperator
local notation "A" => markedSelectedVariationalCoefficient

section Analytic
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
local notation "C(" c "," r ")" => (Set.prod (Metric.closedBall c (r/2)) I)

/-- The actual Q varies uniformly in the initial point simultaneously
over both endpoints and every time between. No norm bound or nearby
Hessian continuity hypothesis is supplied in this audit. -/
example {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r ε : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2)) (hε : 0 < ε) :
    ∃ d > 0, ∀ q ∈ Metric.closedBall c (r/2), ‖q-p‖ < d →
      ∀ t ∈ I, ‖Q F q t-Q F p t‖ < ε :=
  W.selected_second_operator_uniform_comparison hp hε

/-- Test the two independent components of the actual within
differential at the literal final clock, not just the fixed-clock
derivative from the earlier packet. -/
example {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2)) :
    HasFDerivWithinAt (markedSelectedOperatorClockEvaluation F)
      (markedSelectedOperatorClockDifferential F (p,1)) C(c,r) (p,1) ∧
    ∀ u : X × ℝ, markedSelectedOperatorClockDifferential F (p,1) u =
      Q F p 1 u.1+u.2 • (A F p 1).comp (P F p 1) := by
  have h : (p,1) ∈ C(c,r) := ⟨hp,by norm_num⟩
  exact ⟨W.selected_operator_joint_hasFDerivWithinAt h,
    fun u => marked_selected_operator_clock_differential_apply F (p,1) u⟩

end Analytic

section Signed
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "V" => (E × N)
local notation "RR" => (splitLinearRepresentation ρ η)
local notation "Two" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (V →L[ℝ] ℝ)

/-- The actual original signed entry, with Q jointly continuous and
the full unrestricted derivative of P on the open clock. The
literal increments include an independent real clock increment. -/
example (hρ : Continuous (fun q : G × E => ρ q.1 q.2))
    (hη : Continuous (fun q : G × N => η q.1 q.2))
    {O : Set V} {B δ : V → Two} {α : V → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α)
    {x : E} (hx : (x,(0:N)) ∈ O) (hFix : ∀ g : G, ρ g x = x) :
    let c : V := (x,0)
    let F := markedRelativeMoserVector B δ α
    let D := markedPencilLocus B δ (markedRadialCore O)
    ∃ r : ℝ, MarkedSpatialSmallWindow F D c r ∧ Metric.closedBall c r ×ˢ K ⊆ D ∧
      IsOpen (markedInvariantCurveEntry RR c r) ∧ c ∈ markedInvariantCurveEntry RR c r ∧
      ContinuousOn (fun z : V × ℝ => Q F z.1 z.2) (markedInvariantCurveEntry RR c r ×ˢ I) ∧
      ∀ z ∈ markedInvariantCurveEntry RR c r ×ˢ J, ∀ u : V × ℝ,
        fderiv ℝ (fun w : V × ℝ => P F w.1 w.2) z u =
          Q F z.1 z.2 u.1+u.2 • (A F z.1 z.2).comp (P F z.1 z.2) := by
  dsimp only
  obtain ⟨r,W,hD,hOpen,hMem,_,hJ⟩ :=
    exists_actual_marked_closed_clock_joint_operator_derivative ρ η hρ hη h hx hFix
  refine ⟨r,W,hD,hOpen,hMem,hJ.secondOperatorContinuous,?_⟩
  intro z hz u
  change fderiv ℝ (markedSelectedOperatorClockEvaluation _) z u = _
  rw [(hJ.openClockDerivative z hz).fderiv]
  exact marked_selected_operator_clock_differential_apply _ z u

end Signed

#print axioms marked_relative_product_norm_oscillation
#print axioms marked_continuousOn_of_relative_norm_estimate
#print axioms marked_fixed_clock_norm_oscillation
#print axioms MarkedSpatialSmallWindow.selected_second_forcing_uniform_comparison
#print axioms MarkedSpatialSmallWindow.selected_second_operator_two_start_comparison
#print axioms MarkedSpatialSmallWindow.selected_second_operator_uniform_comparison
#print axioms MarkedSpatialSmallWindow.selected_second_operator_joint_continuousOn
#print axioms MarkedSpatialSmallWindow.selected_operator_clock_velocity_continuousOn
#print axioms MarkedSpatialSmallWindow.selected_operator_clock_differential_continuousOn
#print axioms MarkedSpatialSmallWindow.selected_operator_joint_hasFDerivWithinAt
#print axioms MarkedSpatialSmallWindow.selected_joint_operator_derivative_on_open_entry
#print axioms exists_actual_marked_closed_clock_joint_operator_derivative

end Cannas.ActualCoisotropicAffine
