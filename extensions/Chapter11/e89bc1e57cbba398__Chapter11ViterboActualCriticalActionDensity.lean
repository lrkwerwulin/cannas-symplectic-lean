import CannasHarness.Chapter11ViterboActualFenchelHamiltonianCorrespondence
import CannasHarness.Chapter11ViterboActualShiftedLpAsymptotic

/-! Exact physical action at every genuine native L² critical point.
The artificial shift cancels under the integral. In contrast to the
constant-loop calculation, this controls whole periodic trajectories
in the exterior radial completion of a contact collar. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal ENNReal

namespace CannasHarness.Smooth.Ch11ViterboActualCriticalActionDensity
open Ch11ViterboActualNativeDualAction Ch11ViterboActualLpDualQuadratic
open Ch11ViterboActualLpCompactSymmetric Ch11ViterboActualLpIntegralPotential
open Ch11ViterboActualFullLpIntegralSymmetry
open Ch11ViterboActualFenchelConjugate Ch11ViterboActualStrongShiftTaylor
open Ch11ViterboActualShiftedGradientInverse Ch11ViterboActualCriticalHamiltonianCorrespondence
open Ch11ViterboActualFenchelHamiltonianCorrespondence
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpEndomorphism
open Ch11ViterboActualSmoothPeriodicInverse Ch11ViterboActualShiftedLpAsymptotic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def actualViterboCriticalActionDensity (H : E→ℝ) (p : E→E) (x : E) : ℝ :=
  (1/2:ℝ)*inner ℝ (p x) x-H x

theorem actual_viterbo_native_critical_full_action_density
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    {L k : ℝ≥0} (hBk : L<k) (T : ℝ) (hT : 0≤T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hL : LipschitzWith L p) (u : ActualViterboLpForcing E T)
    (hu : fderiv ℝ (actualViterboNativeDualAction J (k:ℝ) T hT (actualViterboFenchelDual k H)) u=0) :
    let x := actualViterboPeriodicInverse J (k:ℝ) T u
    actualViterboNativeDualAction J (k:ℝ) T hT (actualViterboFenchelDual k H) u =
      ∫ t,actualViterboCriticalActionDensity H p (x t) ∂(actualViterboPeriodMeasure T) := by
  let x := actualViterboPeriodicInverse J (k:ℝ) T u
  let K := actualViterboLpEndomorphism J (k:ℝ) T hT
  let μ := actualViterboPeriodMeasure T
  let G := actualViterboFenchelDual k H
  let P := actualViterboShiftInverse hBk p hL
  let Q := actualViterboShiftedGrad k p
  have hP := actual_viterbo_shift_inverse_lipschitz hBk p hL
  have hDG := actual_viterbo_fenchel_dual_hasFDerivAt hBk H p hH hL
  have hQ : Continuous Q := hL.continuous.add (continuous_const.smul continuous_id)
  have hQP : LeftInverse Q P := actual_viterbo_shift_actual_right_inverse hBk p hL
  obtain ⟨_,hUa⟩ := actual_viterbo_dual_critical_to_ordinary_hamiltonian J hJ hJi (k:ℝ) T hT hn
    G P Q hDG hP hQ hQP u hu
  have hPa : (fun t=>P (u t))=ᵐ[μ] x := by
    filter_upwards [hUa] with t ht
    rw [ht]
    exact actual_viterbo_shift_actual_left_inverse hBk p hL (x t)
  have hKa : (K u : ℝ→E)=ᵐ[μ] x :=
    actual_viterbo_Lp_endomorphism_formula_ae J (k:ℝ) T hT u
  have hI : Integrable (fun t=>G (u t)) μ :=
    actual_viterbo_integral_potential_integrable T G P hDG hP u
  have hK : Integrable (fun t=>inner ℝ ((K u) t) (u t)) μ :=
    actual_viterbo_memLp_inner_integrable T (K u) u (Lp.memLp _) (Lp.memLp _)
  change -(1/2:ℝ)*(∫ t,inner ℝ ((K u) t) (u t) ∂μ)+(∫ t,G (u t) ∂μ)=
    ∫ t,actualViterboCriticalActionDensity H p (x t) ∂μ
  rw [←integral_const_mul,←integral_add (hK.const_mul _) hI]
  apply integral_congr_ae
  filter_upwards [hKa,hUa,hPa] with t htK htU htP
  have hV : G (u t)=inner ℝ (u t) (x t)-actualViterboShiftedHamiltonian k H (x t) := by
    have h := actual_viterbo_fenchel_value_formula hBk H p hH hL (u t)
    change G (u t)=inner ℝ (u t) (P (u t))-actualViterboShiftedHamiltonian k H (P (u t)) at h
    rwa [htP] at h
  have hU : u t=p (x t)+(k:ℝ)•x t := htU
  change -(1/2:ℝ)*inner ℝ ((K u) t) (u t)+G (u t)=(1/2:ℝ)*inner ℝ (p (x t)) (x t)-H (x t)
  rw [htK,hV,hU,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_comm (p (x t)) (x t),actualViterboShiftedHamiltonian]
  ring

#print axioms actual_viterbo_native_critical_full_action_density
end CannasHarness.Smooth.Ch11ViterboActualCriticalActionDensity

