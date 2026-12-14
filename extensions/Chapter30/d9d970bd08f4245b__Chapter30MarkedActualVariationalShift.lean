import CannasHarness.Chapter30MarkedSmoothParametricForcedLinear
import CannasHarness.Chapter30MarkedActualJointC1

/-! The original variational operator P, calculated along the original
chosen Γ, differs from the identity by the actual zero-initial forced
linear solver. The identification is literal, by its exact ODE and
uniqueness, and fixes the parameter selected at every clock value. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 512
set_option maxHeartbeats 640000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function
open scoped ContDiff Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "I" => (Icc (0 : ℝ) 1)
local notation "T(" S ")" => (S ×ˢ I)
local notation "EndX" => (X →L[ℝ] X)
local notation "IdX" => (ContinuousLinearMap.id ℝ X)

def markedSelectedClockCoefficient (F : X × ℝ → X) (z : X × ℝ) : EndX :=
  markedSelectedVariationalCoefficient F z.1 z.2

def markedSelectedShiftCoefficient (F : X × ℝ → X) (z : X × ℝ) : EndX →L[ℝ] EndX :=
  markedParametricForcedCoefficientLift (markedSelectedClockCoefficient F z)

variable [CompleteSpace X]

omit [CompleteSpace X] in
theorem marked_spatial_variation_contDiffOn_infty
    {F : X × ℝ → X} {D : Set (X × ℝ)} (hD : IsOpen D) (hF : ContDiffOn ℝ ∞ F D) :
    ContDiffOn ℝ ∞ (markedSpatialVariation F) D := by
  have h : ContDiffOn ℝ ∞ (fderiv ℝ F) D := (contDiffOn_infty_iff_fderiv_of_isOpen hD).1 hF |>.2
  exact h.clm_comp contDiffOn_const

theorem MarkedSpatialSmallWindow.selected_clock_coefficient_contDiffOn_of
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} {S : Set X}
    (W : MarkedSpatialSmallWindow F D c r) (hB : S ⊆ Metric.closedBall c (r/2)) {n : ℕ}
    (hΓ : ContDiffOn ℝ (n:ℕ∞ω) (markedSelectedClockEvaluation F) (T(S))) :
    ContDiffOn ℝ (n:ℕ∞ω) (markedSelectedClockCoefficient F) (T(S)) := by
  let k : X × ℝ → X × ℝ := fun z => (markedSelectedClockEvaluation F z,z.2)
  have hk : ContDiffOn ℝ (n:ℕ∞ω) k (T(S)) := hΓ.prodMk contDiff_snd.contDiffOn
  have hK : MapsTo k (T(S)) D := fun _ hz =>
    W.picard.path_in_domain (W.picard.limit_path (hB hz.1)) hz.2
  exact (contDiffOn_infty.1 (marked_spatial_variation_contDiffOn_infty W.domainOpen W.fieldSmooth) n).comp hk hK

theorem MarkedSpatialSmallWindow.selected_shift_data
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} {S : Set X}
    (W : MarkedSpatialSmallWindow F D c r) (hB : S ⊆ Metric.closedBall c (r/2)) :
    MarkedParametricForcedLinearData S (markedSelectedShiftCoefficient F) (markedSelectedClockCoefficient F) := by
  have hΓ : ContDiffOn ℝ 0 (markedSelectedClockEvaluation F) (T(S)) := contDiffOn_zero.2
    (W.selected_clock_contDiffOn_one.continuousOn.mono (Set.prod_mono hB Subset.rfl))
  have hA := (W.selected_clock_coefficient_contDiffOn_of hB hΓ).continuousOn
  have hL : ContinuousOn (markedSelectedShiftCoefficient F) (T(S)) :=
    (markedParametricForcedCoefficientLift (P := X) (Y := X)).continuous.comp_continuousOn hA
  refine ⟨hL,hA,?_⟩
  intro z hz
  exact (marked_parametric_forced_coefficient_lift_bound (P := X)
    (markedSelectedClockCoefficient F z)).trans (W.coefficient_bound (hB hz.1) z.2 hz.2)

theorem MarkedSpatialSmallWindow.selected_variation_sub_id_eq_actual_forced
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} {S : Set X}
    (W : MarkedSpatialSmallWindow F D c r) (hB : S ⊆ Metric.closedBall c (r/2)) {z : X × ℝ}
    (hz : z ∈ T(S)) :
    markedSelectedVariationalOperator F z.1 z.2-IdX =
      markedParametricForcedLinearSolution (markedSelectedShiftCoefficient F) (markedSelectedClockCoefficient F) z := by
  let p := z.1
  let P := markedSelectedVariationalOperator F p
  let A := markedSelectedVariationalCoefficient F p
  have C : MarkedNativeVariationalCurve A := W.actual_selected_operator_curve (hB hz.1)
  let U := fun t : ℝ => P t-IdX
  have h0 : U 0 = 0 := by
    change markedVariationalOperator A 0-IdX = 0
    rw [C.initial,sub_self]
  have hO (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt U
      (markedSelectedShiftCoefficient F (p,t) (U t)+markedSelectedClockCoefficient F (p,t)) I t := by
    change HasDerivWithinAt U ((A t).comp (P t-IdX)+A t) I t
    rw [ContinuousLinearMap.comp_sub,ContinuousLinearMap.comp_id,sub_add_cancel]
    exact (C.ode t ht).sub_const IdX
  exact (W.selected_shift_data hB).unique_actual_curve hz.1 h0 hO hz.2

end Cannas.ActualCoisotropicAffine
