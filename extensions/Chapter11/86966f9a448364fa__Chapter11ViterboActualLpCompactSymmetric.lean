import CannasHarness.Chapter11ViterboActualLpEndomorphism
import CannasHarness.Chapter11ViterboActualFullLpIntegralSymmetry

/-! The full native L² compact endomorphism is symmetric for the actual
period integral pairing, with no auxiliary inner-product instance needed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 65000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualLpCompactSymmetric
open Ch11ViterboActualLpEndomorphism Ch11ViterboActualFullLpIntegralSymmetry
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualSmoothPeriodicInverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def actualViterboLpPairing (T : ℝ) (f g : ActualViterboLpForcing E T) : ℝ :=
  ∫ t,⟪f t,g t⟫ ∂(actualViterboPeriodMeasure T)

variable [CompleteSpace E]

theorem actual_viterbo_Lp_compact_endomorphism_pairing_symmetric (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (hJiso : ∀v,‖J v‖=‖v‖)
    (k T : ℝ) (hT : 0≤T) (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T)
    (f g : ActualViterboLpForcing E T) :
    actualViterboLpPairing T (actualViterboLpEndomorphism J k T hT f) g=
      actualViterboLpPairing T f (actualViterboLpEndomorphism J k T hT g) := by
  let K := actualViterboLpEndomorphism J k T hT
  have hF := actual_viterbo_Lp_endomorphism_formula_ae J k T hT f
  have hG := actual_viterbo_Lp_endomorphism_formula_ae J k T hT g
  let μ := actualViterboPeriodMeasure T
  change (∫ t,⟪K f t,g t⟫ ∂μ)=(∫ t,⟪f t,K g t⟫ ∂μ)
  calc
    _ = ∫ t in (0:ℝ)..T,⟪actualViterboPeriodicInverse J k T f t,g t⟫ := by
      rw [intervalIntegral.integral_of_le hT]
      apply integral_congr_ae
      filter_upwards [hF] with t ht
      rw [ht]
    _ = ∫ t in (0:ℝ)..T,⟪f t,actualViterboPeriodicInverse J k T g t⟫ :=
      actual_viterbo_full_native_Lp_integral_symmetric J hJ hJiso k T hT hn f g
    _ = _ := by
      rw [intervalIntegral.integral_of_le hT]
      apply integral_congr_ae
      filter_upwards [hG] with t ht
      rw [ht]

#print axioms actual_viterbo_Lp_compact_endomorphism_pairing_symmetric
end CannasHarness.Smooth.Ch11ViterboActualLpCompactSymmetric

