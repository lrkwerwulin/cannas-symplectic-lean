import CannasHarness.Chapter30MarkedParametricForcedLinearContinuity

/-! The inhomogeneous candidate derivative is itself the same actual
zero-initial solver, now in the continuous-linear-operator target.
The original small constant is preserved by left composition. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 512
set_option maxHeartbeats 610000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function
open scoped Topology

variable {P Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "I" => (Icc (0 : ℝ) 1)
local notation "T(" S ")" => (S ×ˢ I)
local notation "EndY" => (Y →L[ℝ] Y)
local notation "DY" => (P →L[ℝ] Y)
local notation "dEndY" => (P →L[ℝ] EndY)

def markedParametricForcedCoefficientLift : EndY →L[ℝ] (DY →L[ℝ] DY) :=
  ContinuousLinearMap.compL ℝ P Y Y

theorem marked_parametric_forced_coefficient_lift_apply (A : EndY) (V : DY) :
    markedParametricForcedCoefficientLift A V = A.comp V :=
  rfl

theorem marked_parametric_forced_coefficient_lift_bound (A : EndY) :
    ‖(markedParametricForcedCoefficientLift (P := P) A)‖ ≤ ‖A‖ := by
  refine (markedParametricForcedCoefficientLift (P := P) A).opNorm_le_bound (norm_nonneg A) ?_
  intro V
  change ‖A.comp V‖ ≤ ‖A‖ * ‖V‖
  exact A.opNorm_comp_le V

def markedParametricForcedDerivativeForcing
    (U : P × ℝ → Y) (A' : P × ℝ → dEndY) (H' : P × ℝ → DY) (z : P × ℝ) : DY :=
  (ContinuousLinearMap.apply ℝ Y (U z)).comp (A' z)+H' z

theorem marked_parametric_forced_derivative_forcing_apply
    (U : P × ℝ → Y) (A' : P × ℝ → dEndY) (H' : P × ℝ → DY) (z : P × ℝ) (u : P) :
    markedParametricForcedDerivativeForcing U A' H' z u = A' z u (U z)+H' z u :=
  rfl

def markedParametricForcedLinearJacobian
    (A : P × ℝ → EndY) (H : P × ℝ → Y)
    (A' : P × ℝ → dEndY) (H' : P × ℝ → DY) : P × ℝ → DY :=
  markedParametricForcedLinearSolution (fun z => markedParametricForcedCoefficientLift (A z))
    (markedParametricForcedDerivativeForcing (markedParametricForcedLinearSolution A H) A' H')

variable [CompleteSpace Y]

theorem MarkedParametricForcedLinearData.derivative_data
    {S : Set P} {A : P × ℝ → Y →L[ℝ] Y} {H : P × ℝ → Y}
    {A' : P × ℝ → P →L[ℝ] (Y →L[ℝ] Y)} {H' : P × ℝ → P →L[ℝ] Y}
    (D : MarkedParametricForcedLinearData S A H)
    (hA' : ContinuousOn A' (T(S))) (hH' : ContinuousOn H' (T(S))) :
    MarkedParametricForcedLinearData S
      (fun z => markedParametricForcedCoefficientLift (P := P) (A z))
      (markedParametricForcedDerivativeForcing (markedParametricForcedLinearSolution A H) A' H') := by
  let e : Y →L[ℝ] (EndY →L[ℝ] Y) := ContinuousLinearMap.apply ℝ Y
  have hE : ContinuousOn (fun z => e (markedParametricForcedLinearSolution A H z)) (T(S)) :=
    e.continuous.comp_continuousOn D.joint_continuousOn
  exact ⟨(markedParametricForcedCoefficientLift (P := P)).continuous.comp_continuousOn D.coefficient,
    (hE.clm_comp hA').add hH',fun z hz => (marked_parametric_forced_coefficient_lift_bound (P := P) (A z)).trans
      (D.small z hz)⟩

theorem MarkedParametricForcedLinearData.jacobian_initial
    {S : Set P} {A : P × ℝ → Y →L[ℝ] Y} {H : P × ℝ → Y}
    {A' : P × ℝ → P →L[ℝ] (Y →L[ℝ] Y)} {H' : P × ℝ → P →L[ℝ] Y}
    (D : MarkedParametricForcedLinearData S A H)
    (hA' : ContinuousOn A' (T(S))) (hH' : ContinuousOn H' (T(S))) {p : P} (hp : p ∈ S) :
    markedParametricForcedLinearJacobian A H A' H' (p,0) = 0 :=
  (D.derivative_data hA' hH').initial hp

theorem MarkedParametricForcedLinearData.jacobian_clock_ode
    {S : Set P} {A : P × ℝ → Y →L[ℝ] Y} {H : P × ℝ → Y}
    {A' : P × ℝ → P →L[ℝ] (Y →L[ℝ] Y)} {H' : P × ℝ → P →L[ℝ] Y}
    (D : MarkedParametricForcedLinearData S A H)
    (hA' : ContinuousOn A' (T(S))) (hH' : ContinuousOn H' (T(S)))
    {p : P} (hp : p ∈ S) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s => markedParametricForcedLinearJacobian A H A' H' (p,s))
      ((A (p,t)).comp (markedParametricForcedLinearJacobian A H A' H' (p,t)) +
        markedParametricForcedDerivativeForcing (markedParametricForcedLinearSolution A H) A' H' (p,t)) I t :=
  (D.derivative_data hA' hH').clock_ode hp ht

theorem MarkedParametricForcedLinearData.applied_jacobian_clock_ode
    {S : Set P} {A : P × ℝ → Y →L[ℝ] Y} {H : P × ℝ → Y}
    {A' : P × ℝ → P →L[ℝ] (Y →L[ℝ] Y)} {H' : P × ℝ → P →L[ℝ] Y}
    (D : MarkedParametricForcedLinearData S A H)
    (hA' : ContinuousOn A' (T(S))) (hH' : ContinuousOn H' (T(S)))
    {p : P} (hp : p ∈ S) (u : P) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s => markedParametricForcedLinearJacobian A H A' H' (p,s) u)
      (A (p,t) (markedParametricForcedLinearJacobian A H A' H' (p,t) u)+
        (A' (p,t) u (markedParametricForcedLinearSolution A H (p,t))+H' (p,t) u)) I t := by
  let V := markedParametricForcedLinearJacobian A H A' H'
  let J := (A (p,t)).comp (V (p,t))+
    markedParametricForcedDerivativeForcing (markedParametricForcedLinearSolution A H) A' H' (p,t)
  let e : DY →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y u
  have hV : HasDerivWithinAt (fun s => V (p,s)) J I t := D.jacobian_clock_ode hA' hH' hp ht
  have hC := e.hasFDerivAt.comp_hasFDerivWithinAt t hV.hasFDerivWithinAt
  have d : HasDerivWithinAt (fun s => e (V (p,s))) (e J) I t := by
    exact hC.hasDerivWithinAt.congr_deriv (by
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply_one])
  simpa only [e,J,ContinuousLinearMap.apply_apply,add_apply,ContinuousLinearMap.comp_apply,
    marked_parametric_forced_derivative_forcing_apply] using d

theorem MarkedParametricForcedLinearData.jacobian_joint_continuousOn
    {S : Set P} {A : P × ℝ → Y →L[ℝ] Y} {H : P × ℝ → Y}
    {A' : P × ℝ → P →L[ℝ] (Y →L[ℝ] Y)} {H' : P × ℝ → P →L[ℝ] Y}
    (D : MarkedParametricForcedLinearData S A H)
    (hA' : ContinuousOn A' (T(S))) (hH' : ContinuousOn H' (T(S))) :
    ContinuousOn (markedParametricForcedLinearJacobian A H A' H') (T(S)) :=
  (D.derivative_data hA' hH').joint_continuousOn

end Cannas.ActualCoisotropicAffine
