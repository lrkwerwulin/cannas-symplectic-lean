import CannasHarness.Chapter11ViterboActualLpIntegralPotential

/-! Viterbo's actual dual action on native L² and its exact critical equation.
The scalar potential here is differentiable with globally Lipschitz gradient;
identifying it with the true Fenchel dual and proving critical point existence
remain separate steps. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 65000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualNativeDualAction
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpEndomorphism
open Ch11ViterboActualLpCompactSymmetric Ch11ViterboActualLpDualQuadratic
open Ch11ViterboActualLpIntegralPotential Ch11ViterboActualSmoothPeriodicInverse
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem actual_viterbo_native_pairing_self (T : ℝ) (f : ActualViterboLpForcing E T) :
    actualViterboLpPairing T f f=‖f‖^2 := by
  simp only [actualViterboLpPairing,real_inner_self_eq_norm_sq,actual_viterbo_Lp_sq_norm_eq_energy]

theorem actual_viterbo_native_pairing_CLM_zero_iff (T : ℝ) (f : ActualViterboLpForcing E T) :
    actualViterboLpPairingCLM T f=0 ↔ f=0 := by
  constructor
  · intro h
    have he := congrArg (fun B : ActualViterboLpForcing E T→L[ℝ]ℝ=>B f) h
    change actualViterboLpPairing T f f=0 at he
    rw [actual_viterbo_native_pairing_self] at he
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp he)
  · rintro rfl
    rw [map_zero]

def actualViterboNativeDualAction (J : E→L[ℝ]E) (k T : ℝ) (hT : 0≤T) (G : E→ℝ)
    (u : ActualViterboLpForcing E T) : ℝ :=
  actualViterboDualQuadratic T (actualViterboLpEndomorphism J k T hT) u+
    actualViterboIntegralPotential T G u

variable [CompleteSpace E]

theorem actual_viterbo_native_dual_hasFDerivAt (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (hJiso : ∀v,‖J v‖=‖v‖)
    (k T : ℝ) (hT : 0≤T) (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T)
    (G : E→ℝ) (p : E→E) (hG : ∀x,HasFDerivAt G (innerSL ℝ (p x)) x)
    {L : ℝ≥0} (hL : LipschitzWith L p) (u : ActualViterboLpForcing E T) :
    HasFDerivAt (actualViterboNativeDualAction J k T hT G)
      (actualViterboLpPairingCLM T
        (actualViterboNativeLpGradient T p hL u-actualViterboLpEndomorphism J k T hT u)) u := by
  let K := actualViterboLpEndomorphism J k T hT
  let A : ActualViterboLpForcing E T→L[ℝ]ActualViterboLpForcing E T→L[ℝ]ℝ := actualViterboLpPairingCLM T
  let N := actualViterboNativeLpGradient T p hL
  have hQ : HasFDerivAt (actualViterboDualQuadratic T K) (-A (K u)) u :=
    actual_viterbo_original_quadratic_hasFDerivAt J hJ hJiso k T hT hn u
  have hP : HasFDerivAt (actualViterboIntegralPotential T G) (A (N u)) u :=
    actual_viterbo_integral_potential_hasFDerivAt T G p hG hL u
  have h := hQ.add hP
  change HasFDerivAt (actualViterboNativeDualAction J k T hT G) (-A (K u)+A (N u)) u at h
  change HasFDerivAt (actualViterboNativeDualAction J k T hT G) (A (N u-K u)) u
  have he : A (N u-K u)= -A (K u)+A (N u) := by rw [map_sub]; abel
  rw [he]
  exact h

theorem actual_viterbo_native_dual_critical_iff (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (hJiso : ∀v,‖J v‖=‖v‖)
    (k T : ℝ) (hT : 0≤T) (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T)
    (G : E→ℝ) (p : E→E) (hG : ∀x,HasFDerivAt G (innerSL ℝ (p x)) x)
    {L : ℝ≥0} (hL : LipschitzWith L p) (u : ActualViterboLpForcing E T) :
    fderiv ℝ (actualViterboNativeDualAction J k T hT G) u=0 ↔
      actualViterboNativeLpGradient T p hL u=actualViterboLpEndomorphism J k T hT u := by
  rw [(actual_viterbo_native_dual_hasFDerivAt J hJ hJiso k T hT hn G p hG hL u).fderiv,
    actual_viterbo_native_pairing_CLM_zero_iff,sub_eq_zero]

theorem actual_viterbo_native_dual_critical_ae_equation (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (hJiso : ∀v,‖J v‖=‖v‖)
    (k T : ℝ) (hT : 0≤T) (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T)
    (G : E→ℝ) (p : E→E) (hG : ∀x,HasFDerivAt G (innerSL ℝ (p x)) x)
    {L : ℝ≥0} (hL : LipschitzWith L p) (u : ActualViterboLpForcing E T) :
    fderiv ℝ (actualViterboNativeDualAction J k T hT G) u=0 ↔
      (fun t=>p (u t)) =ᵐ[actualViterboPeriodMeasure T] actualViterboPeriodicInverse J k T u := by
  rw [actual_viterbo_native_dual_critical_iff J hJ hJiso k T hT hn G p hG hL]
  constructor
  · intro h
    have hg := actual_viterbo_native_Lp_gradient_ae T p hL u
    rw [h] at hg
    exact hg.symm.trans (actual_viterbo_Lp_endomorphism_formula_ae J k T hT u)
  · intro h
    exact Lp.ext ((actual_viterbo_native_Lp_gradient_ae T p hL u).trans
      (h.trans (actual_viterbo_Lp_endomorphism_formula_ae J k T hT u).symm))

#print axioms actual_viterbo_native_dual_hasFDerivAt
#print axioms actual_viterbo_native_dual_critical_iff
#print axioms actual_viterbo_native_dual_critical_ae_equation
end CannasHarness.Smooth.Ch11ViterboActualNativeDualAction

