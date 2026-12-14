import CannasHarness.Chapter30MarkedActualSecondVariationalCoefficient

/-! Construct Qₚ on the actual original clock from the actual Aₚ and Hₚ.
This gives the inhomogeneous second variational ODE with a true
evaluation on tangent vectors. The identity Qₚ = DₚPₚ is deliberately
not concluded in this module. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 2500
set_option maxHeartbeats 420000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set

section Variational
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "EndX" => (X →L[ℝ] X)
local notation "VarX" => (X →L[ℝ] EndX)
local notation "I" => (Icc (0 : ℝ) 1)

def markedSecondVariationLeft (A : EndX) (Q : VarX) : VarX :=
  (ContinuousLinearMap.compL ℝ X X X A).comp Q

theorem marked_second_variation_left_apply (A : EndX) (Q : VarX) (u : X) :
    markedSecondVariationLeft A Q u = A.comp (Q u) := rfl

theorem marked_second_variation_left_bound (A : EndX) (Q : VarX) :
    ‖markedSecondVariationLeft A Q‖ ≤ ‖A‖*‖Q‖ := by
  have hN : 0 ≤ ‖A‖*‖Q‖ := mul_nonneg (norm_nonneg A) (norm_nonneg Q)
  refine (markedSecondVariationLeft A Q).opNorm_le_bound (M := ‖A‖*‖Q‖) hN ?_
  intro u
  rw [marked_second_variation_left_apply]
  calc
    _ ≤ ‖A‖*‖Q u‖ := ContinuousLinearMap.opNorm_comp_le A (Q u)
    _ ≤ ‖A‖*(‖Q‖*‖u‖) := mul_le_mul_of_nonneg_left (Q.le_opNorm u) (norm_nonneg A)
    _ = _ := (mul_assoc _ _ _).symm

theorem marked_second_variation_left_continuousOn
    {A : ℝ → EndX} (hA : ContinuousOn A I) :
    ContinuousOn (fun z : VarX × ℝ => markedSecondVariationLeft (A z.2) z.1)
      ((univ : Set VarX) ×ˢ I) := by
  have hS : MapsTo (Prod.snd : VarX × ℝ → ℝ) ((univ : Set VarX) ×ˢ I) I :=
    fun _ hz => hz.2
  have hA' := hA.comp (continuous_snd (X := VarX) (Y := ℝ)).continuousOn hS
  have hLeft := (ContinuousLinearMap.compL ℝ X X X).continuous.comp_continuousOn hA'
  exact hLeft.clm_comp continuous_fst.continuousOn

variable [CompleteSpace X]

def markedSelectedSecondVariationalOperator (F : X × ℝ → X) (p : X) (t : ℝ) : VarX :=
  markedForcedVariationalOperator (fun s => markedSecondVariationLeft (markedSelectedVariationalCoefficient F p s))
    (markedSelectedSecondForcing F p) t

structure MarkedNativeSecondVariationalCurve (F : X × ℝ → X) (p : X) : Prop where
  initial : markedSelectedSecondVariationalOperator F p 0 = 0
  ode : ∀ t ∈ I, HasDerivWithinAt (markedSelectedSecondVariationalOperator F p)
    (markedSecondVariationLeft (markedSelectedVariationalCoefficient F p t)
      (markedSelectedSecondVariationalOperator F p t) +
        markedSelectedSecondForcing F p t) I t

private theorem marked_second_clock_section_continuousOn
    {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {f : Y × ℝ → Z} {s : Set Y} {p : Y}
    (hf : ContinuousOn f (s ×ˢ I)) (hp : p ∈ s) :
    ContinuousOn (fun t : ℝ => f (p,t)) I := by
  have hEntry : Continuous (fun t : ℝ => (p,t)) := continuous_const.prodMk continuous_id
  have hMap : MapsTo (fun t : ℝ => (p,t)) I (s ×ˢ I) := fun _ ht => ⟨hp,ht⟩
  exact hf.comp hEntry.continuousOn hMap

theorem MarkedSpatialSmallWindow.actual_selected_second_operator_curve
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2)) :
    MarkedNativeSecondVariationalCurve F p := by
  let A : ℝ → EndX := markedSelectedVariationalCoefficient F p
  let H : ℝ → VarX := markedSelectedSecondForcing F p
  let L : ℝ → VarX → VarX := fun t => markedSecondVariationLeft (A t)
  have hAC : ContinuousOn A I := W.coefficient_continuousOn hp
  have hA : ContinuousOn (fun z : VarX × ℝ => L z.2 z.1) ((univ : Set VarX) ×ˢ I) :=
    marked_second_variation_left_continuousOn (X := X) (A := A) hAC
  have hH : ContinuousOn H I :=
    marked_second_clock_section_continuousOn (Y := X) (Z := VarX)
      (f := fun z => markedSelectedSecondForcing F z.1 z.2)
      (W.selected_second_forcing_continuousOn) hp
  have hZ (t : ℝ) (_ : t ∈ I) : L t 0 = 0 :=
    ContinuousLinearMap.comp_zero (ContinuousLinearMap.compL ℝ X X X (A t))
  have hL (t : ℝ) (ht : t ∈ I) (Q Q' : VarX) :
      ‖L t Q-L t Q'‖ ≤ (1/8:ℝ)*‖Q-Q'‖ := by
    have hEq : L t Q - L t Q' = L t (Q-Q') := by
      dsimp only [L,markedSecondVariationLeft]
      rw [ContinuousLinearMap.comp_sub]
    rw [hEq]
    exact (marked_second_variation_left_bound (A t) (Q-Q')).trans
      (mul_le_mul_of_nonneg_right (W.coefficient_bound hp t ht) (norm_nonneg (Q-Q')))
  have hQ : MarkedNativeForcedVariationalCurve (Y := VarX) L H :=
    marked_native_forced_variational_curve (Y := VarX) (L := L) (H := H) hA hH hZ hL
  refine ⟨?_,?_⟩
  · change markedForcedVariationalOperator L H 0 = 0
    exact hQ.initial
  · intro t ht
    change HasDerivWithinAt (markedForcedVariationalOperator L H)
      (L t (markedForcedVariationalOperator L H t) + H t) I t
    exact hQ.ode t ht

private theorem marked_second_operator_clock_map
    {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : Y →L[ℝ] Z) {f : ℝ → Y} {a : Y} {t : ℝ}
    (h : HasDerivWithinAt f a I t) :
    HasDerivWithinAt (fun s => e (f s)) (e a) I t := by
  let J := ContinuousLinearMap.toSpanSingleton ℝ a
  have hJ : HasFDerivWithinAt f J I t := h.hasFDerivWithinAt
  have he : HasFDerivAt e e (f t) := e.hasFDerivAt
  have hC : HasFDerivWithinAt (fun s => e (f s)) (e.comp J) I t :=
    he.comp_hasFDerivWithinAt t hJ
  exact hC.hasDerivWithinAt.congr_deriv (by
    simp only [ContinuousLinearMap.comp_apply,J,ContinuousLinearMap.toSpanSingleton_apply_one])

omit [CompleteSpace X] in
theorem MarkedNativeSecondVariationalCurve.eval_ode
    {F : X × ℝ → X} {p : X} (Q : MarkedNativeSecondVariationalCurve F p)
    (u : X) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s => markedSelectedSecondVariationalOperator F p s u)
      ((markedSelectedVariationalCoefficient F p t).comp
        (markedSelectedSecondVariationalOperator F p t u) +
        (markedSelectedCoefficientVariation F p t u).comp
          (markedSelectedVariationalOperator F p t)) I t := by
  let e : VarX →L[ℝ] EndX := ContinuousLinearMap.apply ℝ EndX u
  let a := markedSecondVariationLeft (markedSelectedVariationalCoefficient F p t)
      (markedSelectedSecondVariationalOperator F p t) + markedSelectedSecondForcing F p t
  have h := marked_second_operator_clock_map (Y := VarX) (Z := EndX) e
    (f := markedSelectedSecondVariationalOperator F p) (a := a) (t := t) (Q.ode t ht)
  simpa only [map_add,e,a,ContinuousLinearMap.apply_apply,marked_second_variation_left_apply,
    marked_selected_second_forcing_apply] using h

theorem MarkedSpatialSmallWindow.selected_second_operator_bound
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r C : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2))
    (hC : 0 ≤ C) (hH : ∀ t ∈ I, ‖markedSelectedSecondForcing F p t‖ ≤ C) :
    ∀ t ∈ I, ‖markedSelectedSecondVariationalOperator F p t‖ ≤ (8/7:ℝ)*C := by
  have Q := W.actual_selected_second_operator_curve hp
  exact marked_small_applied_forced_residual_bound Q.initial Q.ode
    (fun t ht Z => (marked_second_variation_left_bound (markedSelectedVariationalCoefficient F p t) Z).trans
      (mul_le_mul_of_nonneg_right (W.coefficient_bound hp t ht) (norm_nonneg Z))) hC hH

end Variational

section OriginalSignedPencil
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "V" => (E × N)
local notation "RR" => (splitLinearRepresentation ρ η)
local notation "Two" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (V →L[ℝ] ℝ)
local notation "Op" => (V →L[ℝ] V)
local notation "Var" => (V →L[ℝ] Op)
local notation "I" => (Icc (0 : ℝ) 1)
local notation "K" => (Icc (-1 : ℝ) 2)

/-- The actual signed-pencil producer supplies its own window,
operator, Hessian forcing and second variational solution. This
supports higher regularity but is not an assertion of C². -/
theorem exists_actual_marked_second_variational_operator
    (hρ : Continuous (fun q : G × E => ρ q.1 q.2))
    (hη : Continuous (fun q : G × N => η q.1 q.2))
    {O : Set V} {B δ : V → Two} {α : V → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α)
    {x : E} (hx : (x,(0:N)) ∈ O) (hFix : ∀ g : G, ρ g x = x) :
    let c : V := (x,0)
    let F := markedRelativeMoserVector B δ α
    let D := markedPencilLocus B δ (markedRadialCore O)
    ∃ r : ℝ, MarkedSpatialSmallWindow F D c r ∧ Metric.closedBall c r ×ˢ K ⊆ D ∧
      IsOpen (markedInvariantCurveEntry RR c r) ∧ c ∈ markedInvariantCurveEntry RR c r ∧
      MarkedSelectedJointC1 F (markedInvariantCurveEntry RR c r) ∧
      (∀ p ∈ markedInvariantCurveEntry RR c r, MarkedNativeSecondVariationalCurve F p ∧
        ∀ t ∈ I, HasFDerivAt (fun q => markedSelectedVariationalCoefficient F q t)
          (markedSelectedCoefficientVariation F p t) p) := by
  let c : V := (x,0)
  obtain ⟨r,W,hD,hOpen,hMem,hC1,_⟩ :=
    exists_actual_marked_closed_clock_joint_C1 ρ η hρ hη h hx hFix
  let S := markedInvariantCurveEntry RR c r
  have hBall : S ⊆ Metric.ball c (r/2) := compactLinearInvariantCore_subset RR _
  refine ⟨r,W,hD,hOpen,hMem,hC1,?_⟩
  intro p hp
  have hp' := hBall hp
  exact ⟨W.actual_selected_second_operator_curve (Metric.ball_subset_closedBall hp'),
    fun _ ht => W.selected_coefficient_hasFDerivAt hp' ht⟩

end OriginalSignedPencil
end Cannas.ActualCoisotropicAffine
