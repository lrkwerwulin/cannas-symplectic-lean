import CannasHarness.Chapter11ViterboActualLinkingSpectralWindow
import CannasHarness.Chapter11ViterboActualNativeSpectralSignBounds
import CannasHarness.Chapter11ViterboActualConstantCriticalValue
set_option autoImplicit false
set_option warningAsError true
open CannasHarness.Smooth
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpEndomorphism
open Ch11ViterboActualLinkingSpectralWindow Ch11ViterboActualConstantCriticalValue
open Ch11ViterboActualNativeSpectralSignBounds

theorem auditActualFirstPositiveNativeMode
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v)
    (k T : ℝ) (hk : 0<k) (hT : 0<T) (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T)
    (s : ℝ) (hs : (2*Real.pi)/T<2*s) (v : E) (hv : v≠0) :
    ∃ u : ActualViterboLpForcing E T,u≠0 ∧
      actualViterboLpEndomorphism J k T hT.le u=(k+(2*Real.pi)/T)⁻¹•u ∧
      1/(k+2*s)<(k+(2*Real.pi)/T)⁻¹ ∧ (k+(2*Real.pi)/T)⁻¹<1/k :=
  actual_viterbo_first_positive_mode_in_linking_window J hJ k T hk hT hn s hs v hv

#print axioms auditActualFirstPositiveNativeMode
#print axioms actual_viterbo_native_dual_spectral_upper
#print axioms actual_viterbo_native_dual_nonpositive_on_positive_spectrum_side
#print axioms actual_viterbo_positive_native_critical_not_constant

