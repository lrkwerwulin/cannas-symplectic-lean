import CannasHarness.Chapter30MarkedActualSecondVariationalOperator

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 512
set_option maxHeartbeats 460000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set

local notation "I" => (Icc (0 : ℝ) 1)
local notation "K" => (Icc (-1 : ℝ) 2)

section OriginalExpandedFormula
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "V" => (E × N)
local notation "RR" => (splitLinearRepresentation ρ η)
local notation "Two" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (V →L[ℝ] ℝ)
local notation "Op" => (V →L[ℝ] V)
local notation "Q" => markedSelectedSecondVariationalOperator
local notation "P" => markedSelectedVariationalOperator

/-- A literal native sanity test: on the exact signed field, expand
the forcing with the true second spatial derivative and the two
actual P factors. There is no hypothesis supplying an operator curve
or its derivative or a Hessian. -/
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
      ∀ p ∈ markedInvariantCurveEntry RR c r, Q F p 0 = 0 ∧
        ∀ t ∈ I, ∀ u : V,
          let S := (markedPicardLimit F p t,t)
          let A := (fderiv ℝ F S).comp (ContinuousLinearMap.inl ℝ V ℝ)
          let B' := fderiv ℝ (fun z : V × ℝ =>
            (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ V ℝ)) S
          let H := (B' (P F p t u,0)).comp (P F p t)
          HasDerivWithinAt (fun s => Q F p s u) (A.comp (Q F p t u) + H) I t := by
  dsimp only
  obtain ⟨r,W,hD,hOpen,hMem,_,h2⟩ :=
    exists_actual_marked_second_variational_operator ρ η hρ hη h hx hFix
  refine ⟨r,W,hD,hOpen,hMem,?_⟩
  intro p hp
  exact ⟨(h2 p hp).1.initial,fun t ht u => (h2 p hp).1.eval_ode u ht⟩

example {F : V × ℝ → V} {D : Set (V × ℝ)} {c p : V} {r t : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.ball c (r/2)) (ht : t ∈ I) :
    HasFDerivAt
      (fun q : V => (fderiv ℝ F (markedPicardLimit F q t,t)).comp (ContinuousLinearMap.inl ℝ V ℝ))
      ((fderiv ℝ (fun z : V × ℝ => (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ V ℝ))
        (markedPicardLimit F p t,t)).comp
          ((ContinuousLinearMap.inl ℝ V ℝ).comp (P F p t))) p :=
  W.selected_coefficient_hasFDerivAt hp ht

end OriginalExpandedFormula

section NonzeroForcingCalibration

/-- Independent scalar calibration of the same actual forced-Picard
constructor: zero homogeneous term and unit forcing yield t. The
curried operator and signed clock have separate literal tests above. -/
example (t : ℝ) (ht : t ∈ I) :
    markedForcedVariationalOperator (fun (_ : ℝ) (_ : ℝ) => 0) (fun _ => 1) t = t := by
  let L : ℝ → ℝ → ℝ := fun _ _ => 0
  let H : ℝ → ℝ := fun _ => 1
  let Q := markedForcedVariationalOperator L H
  have hL (s : ℝ) (_ : s ∈ I) (v : ℝ) : ‖L s v‖ ≤ (1/8:ℝ)*‖v‖ := by
    change ‖(0:ℝ)‖ ≤ (1/8:ℝ)*‖v‖
    rw [norm_zero]
    positivity
  have hLip (s : ℝ) (hs : s ∈ I) (v w : ℝ) :
      ‖L s v-L s w‖ ≤ (1/8:ℝ)*‖v-w‖ := by
    change ‖(0:ℝ)-(0:ℝ)‖ ≤ (1/8:ℝ)*‖v-w‖
    rw [sub_zero,norm_zero]
    exact (norm_zero (E := ℝ)).symm.le.trans (hL s hs (v-w))
  have hQ : MarkedNativeForcedVariationalCurve (Y := ℝ) L H :=
    marked_native_forced_variational_curve (Y := ℝ) (L := L) (H := H)
      continuousOn_const continuousOn_const (fun _ _ => rfl) hLip
  let Z : ℝ → ℝ := fun s => Q s - s
  have h0 : Z 0 = 0 := by
    change markedForcedVariationalOperator L H 0 - (0:ℝ) = 0
    rw [hQ.initial,sub_zero]
  have hD (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt Z (L s (Z s) + 0) I s := by
    have h1 := hQ.ode s hs
    have h2 : HasDerivWithinAt (fun u : ℝ => u) 1 I s := (hasDerivAt_id s).hasDerivWithinAt
    refine (h1.sub h2).congr_deriv ?_
    change (0:ℝ) + 1 - 1 = (0:ℝ) + 0
    norm_num
  have hN := marked_small_applied_forced_residual_bound (Y := ℝ) (L := L)
    (H := fun _ => (0:ℝ)) (Z := Z) h0 hD hL
      (C := 0) le_rfl (fun _ _ => by rw [norm_zero]) t ht
  have hN0 : ‖Z t‖ ≤ 0 := by simpa only [mul_zero] using hN
  have hZ : Z t = 0 := norm_eq_zero.mp (le_antisymm hN0 (norm_nonneg (Z t)))
  exact sub_eq_zero.mp hZ

end NonzeroForcingCalibration

#print axioms marked_small_applied_forced_residual_bound
#print axioms marked_small_forced_residual_bound
#print axioms marked_forced_variational_window
#print axioms marked_native_forced_variational_curve
#print axioms MarkedNativeForcedVariationalCurve.uniform_forcing_bound
#print axioms marked_spatial_variation_contDiffOn
#print axioms marked_spatial_variation_derivative_is_actual
#print axioms MarkedSpatialSmallWindow.selected_coefficient_hasFDerivAt
#print axioms MarkedSpatialSmallWindow.selected_coefficient_variation_continuousOn
#print axioms MarkedSpatialSmallWindow.selected_second_forcing_continuousOn
#print axioms marked_second_variation_left_bound
#print axioms MarkedSpatialSmallWindow.actual_selected_second_operator_curve
#print axioms MarkedNativeSecondVariationalCurve.eval_ode
#print axioms MarkedSpatialSmallWindow.selected_second_operator_bound
#print axioms exists_actual_marked_second_variational_operator

end Cannas.ActualCoisotropicAffine
