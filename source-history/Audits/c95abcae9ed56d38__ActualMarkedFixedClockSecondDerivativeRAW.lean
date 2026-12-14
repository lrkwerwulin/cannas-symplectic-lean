import CannasHarness.Chapter30MarkedActualSignedOffmarkSecondDerivative

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 3000
set_option maxHeartbeats 350000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
local notation "I" => (Icc (0 : ℝ) 1)
local notation "K" => (Icc (-1 : ℝ) 2)

section Analytic
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
local notation "P" => markedSelectedVariationalOperator
local notation "Q" => markedSelectedSecondVariationalOperator

/-- The moving-coefficient little-o has one radius for all real
clock times. Expand the Hessian using the two genuine fderivs. -/
example {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r ε : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2)) (hε : 0 < ε) :
    ∃ d > 0, ∀ q ∈ Metric.closedBall c (r/2), ‖q-p‖ < d →
      ∀ t ∈ I,
        let f := fun z : X × ℝ => (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ X ℝ)
        let z := (markedPicardLimit F p t,t)
        ‖f (markedPicardLimit F q t,t)-f z-(fderiv ℝ f z) (P F p t (q-p),0)‖ ≤ ε*‖q-p‖ :=
  W.selected_coefficient_residual_uniform hp hε

/-- A closed half-ball initial point still has the actual within
operator derivative on the fixed final clock. -/
example {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2)) :
    HasFDerivWithinAt (fun q => P F q 1) (Q F p 1) (Metric.closedBall c (r/2)) p :=
  W.selected_operator_hasFDerivWithinAt hp (by norm_num)

end Analytic

section OriginalSigned
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "V" => (E × N)
local notation "RR" => (splitLinearRepresentation ρ η)
local notation "Two" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (V →L[ℝ] ℝ)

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
      (∀ p ∈ markedInvariantCurveEntry RR c r, ∀ t ∈ I,
        fderiv ℝ (fderiv ℝ (fun q => markedPicardLimit F q t)) p =
          markedSelectedSecondVariationalOperator F p t) := by
  dsimp only
  obtain ⟨r,W,hD,hOpen,hMem,_,hQ⟩ :=
    exists_actual_marked_fixed_clock_second_spatial_derivative ρ η hρ hη h hx hFix
  exact ⟨r,W,hD,hOpen,hMem,fun p hp t ht => ((hQ p hp t ht).2).fderiv⟩

end OriginalSigned

#print axioms MarkedSpatialSmallWindow.selected_field_hessian_continuousOn
#print axioms MarkedSpatialSmallWindow.selected_field_hessian_bounded
#print axioms MarkedSpatialSmallWindow.field_hessian_uniform_oscillation_at_path
#print axioms MarkedSpatialSmallWindow.coefficient_field_remainder_uniform_at_path
#print axioms MarkedSpatialSmallWindow.selected_coefficient_residual_uniform
#print axioms MarkedSpatialSmallWindow.selected_second_operator_time_continuousOn
#print axioms MarkedSpatialSmallWindow.selected_second_operator_norm_cap
#print axioms MarkedSpatialSmallWindow.selected_operator_residual_uniform
#print axioms MarkedSpatialSmallWindow.selected_operator_hasFDerivWithinAt
#print axioms MarkedSpatialSmallWindow.selected_operator_hasFDerivAt
#print axioms MarkedSpatialSmallWindow.selected_fderiv_hasFDerivAt
#print axioms exists_actual_marked_fixed_clock_second_spatial_derivative

end Cannas.ActualCoisotropicAffine
