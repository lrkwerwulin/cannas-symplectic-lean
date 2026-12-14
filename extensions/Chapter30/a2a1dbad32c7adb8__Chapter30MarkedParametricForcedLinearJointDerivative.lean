import CannasHarness.Chapter30MarkedParametricForcedLinearActualJacobian
import CannasHarness.Chapter30MarkedSmoothClosedClockIntegral

/-! The actual solution and its actual parameter variation are both
integrals of their literal right sides. Reusing the differentiated
finite-mesh integral assembles the joint differential, including
at the endpoints within the original closed clock. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 512
set_option maxHeartbeats 680000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function
open scoped Topology

variable {P Y : Type} [NormedAddCommGroup P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "I" => (Icc (0 : ℝ) 1)
local notation "T(" S ")" => (S ×ˢ I)
local notation "EndY" => (Y →L[ℝ] Y)

def markedParametricForcedRhs (A : P × ℝ → EndY) (H : P × ℝ → Y) (z : P × ℝ) : Y :=
  A z (markedParametricForcedLinearSolution A H z)+H z

section First
variable [CompleteSpace Y]

theorem MarkedParametricForcedLinearData.rhs_continuousOn
    {S : Set P} {A : P × ℝ → Y →L[ℝ] Y} {H : P × ℝ → Y} (D : MarkedParametricForcedLinearData S A H) :
    ContinuousOn (markedParametricForcedRhs A H) (T(S)) :=
  (D.coefficient.clm_apply D.joint_continuousOn).add D.forcing

theorem MarkedParametricForcedLinearData.rhs_integral_eq
    {S : Set P} {A : P × ℝ → Y →L[ℝ] Y} {H : P × ℝ → Y}
    (D : MarkedParametricForcedLinearData S A H) {z : P × ℝ} (hz : z ∈ T(S)) :
    markedClockParameterIntegral (markedParametricForcedRhs A H) z =
      markedParametricForcedLinearSolution A H z := by
  have hR := marked_closed_clock_slice_continuousOn D.rhs_continuousOn hz.1
  have hh := marked_endpoint_integral_eq_sub_of_hasDerivWithinAt isCompact_Icc (convex_Icc 0 1)
    hR (fun t ht => D.clock_ode hz.1 ht) (left_mem_Icc.2 zero_le_one) hz.2
  rw [D.initial hz.1,sub_zero] at hh
  exact hh

end First

variable [NormedSpace ℝ P]
local notation "DY" => (P →L[ℝ] Y)
local notation "dEndY" => (P →L[ℝ] EndY)

def markedParametricForcedRhsJacobian (A : P × ℝ → EndY) (H : P × ℝ → Y)
    (A' : P × ℝ → dEndY) (H' : P × ℝ → DY) : P × ℝ → DY :=
  markedParametricForcedRhs (fun z => markedParametricForcedCoefficientLift (A z))
    (markedParametricForcedDerivativeForcing (markedParametricForcedLinearSolution A H) A' H')

theorem marked_parametric_forced_rhs_jacobian_apply (A : P × ℝ → EndY) (H : P × ℝ → Y)
    (A' : P × ℝ → dEndY) (H' : P × ℝ → DY) (z : P × ℝ) (u : P) :
    markedParametricForcedRhsJacobian A H A' H' z u =
      A z (markedParametricForcedLinearJacobian A H A' H' z u)+
        (A' z u (markedParametricForcedLinearSolution A H z)+H' z u) :=
  rfl

def markedParametricForcedSolutionDifferential (A : P × ℝ → EndY) (H : P × ℝ → Y)
    (A' : P × ℝ → dEndY) (H' : P × ℝ → DY) (z : P × ℝ) : P × ℝ →L[ℝ] Y :=
  (markedParametricForcedLinearJacobian A H A' H' z).comp (ContinuousLinearMap.fst ℝ P ℝ)+
    (ContinuousLinearMap.snd ℝ P ℝ).smulRight (markedParametricForcedRhs A H z)

theorem marked_parametric_forced_solution_differential_apply
    (A : P × ℝ → EndY) (H : P × ℝ → Y)
    (A' : P × ℝ → dEndY) (H' : P × ℝ → DY) (z u : P × ℝ) :
    markedParametricForcedSolutionDifferential A H A' H' z u =
      markedParametricForcedLinearJacobian A H A' H' z u.1+
        u.2 • markedParametricForcedRhs A H z := by
  simp [markedParametricForcedSolutionDifferential]

variable [CompleteSpace Y]

theorem MarkedParametricForcedLinearData.joint_hasFDerivWithinAt
    {S : Set P} {A : P × ℝ → Y →L[ℝ] Y} {H : P × ℝ → Y}
    {A' : P × ℝ → P →L[ℝ] (Y →L[ℝ] Y)} {H' : P × ℝ → P →L[ℝ] Y}
    (D : MarkedParametricForcedLinearData S A H) (hS : IsOpen S)
    (hA' : ContinuousOn A' (T(S))) (hH' : ContinuousOn H' (T(S)))
    (hA : ∀ p ∈ S, ∀ t ∈ I, HasFDerivAt (fun q => A (q,t)) (A' (p,t)) p)
    (hH : ∀ p ∈ S, ∀ t ∈ I, HasFDerivAt (fun q => H (q,t)) (H' (p,t)) p)
    {z : P × ℝ} (hz : z ∈ T(S)) :
    HasFDerivWithinAt (markedParametricForcedLinearSolution A H)
      (markedParametricForcedSolutionDifferential A H A' H' z) (T(S)) z := by
  let U := markedParametricForcedLinearSolution A H
  let V := markedParametricForcedLinearJacobian A H A' H'
  let B := markedParametricForcedRhs A H
  let C := markedParametricForcedRhsJacobian A H A' H'
  have D' := D.derivative_data hA' hH'
  have hC : ContinuousOn C (T(S)) := D'.rhs_continuousOn
  have hCD (p : P) (hp : p ∈ S) (t : ℝ) (ht : t ∈ I) :
      HasFDerivAt (fun q => B (q,t)) (C (p,t)) p := by
    have hu : HasFDerivAt (fun q => U (q,t)) (V (p,t)) p :=
      D.held_clock_hasFDerivAt hS hA' hH' hA hH hp ht
    have he : (A (p,t)).comp (V (p,t)) + (A' (p,t)).flip (U (p,t)) + H' (p,t) = C (p,t) := by
      ext u
      simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,C,
        marked_parametric_forced_rhs_jacobian_apply,add_assoc,U,V]
    have h := ((hA p hp t ht).clm_apply hu).add (hH p hp t ht)
    exact he ▸ h
  have hF := marked_clock_integral_joint_hasFDerivWithinAt hS D.rhs_continuousOn hC hCD hz
  have hIdentity : EqOn U (markedClockParameterIntegral B) (T(S)) :=
    fun _ h => (D.rhs_integral_eq h).symm
  have hV : markedClockParameterIntegral C z = V z := D'.rhs_integral_eq hz
  have hh := hF.congr' hIdentity hz
  rw [markedClockIntegralDifferential,hV] at hh
  exact hh

end Cannas.ActualCoisotropicAffine
