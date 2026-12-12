import CannasHarness.Chapter11ViterboActualNativePalaisSmale

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 350000
noncomputable section
open Set Function Filter Topology MeasureTheory Module End
open scoped NNReal ENNReal RealInnerProductSpace

namespace CannasHarness.Smooth
open Ch11ViterboActualNativePalaisSmale
open Ch11ViterboCompactPalaisSmale Ch11ViterboActualPeriodicResolventNonresonance
open Ch11ViterboActualShiftedLpAsymptotic Ch11ViterboActualNativeDualDerivativeLipschitz
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpEndomorphism
open Ch11ViterboActualLpDualQuadratic Ch11ViterboActualLpIntegralPotential
open Ch11ViterboActualNativeDualAction Ch11ViterboActualFenchelConjugate
open Ch11ViterboActualShiftedGradientInverse Ch11ViterboActualFenchelHamiltonianCorrespondence
open Ch11ViterboActualContinuousHamiltonianCurve Ch11ViterboActualSmoothPeriodicInverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E] [FiniteDimensional ℝ E]

theorem ActualViterboNativePalaisSmaleRaw (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    {L k : ℝ≥0} (hBk : L<k) (T : ℝ) (hT : 0≤T)
    (hnk : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hL : LipschitzWith L p) (ell B : ℝ) (hA : (k:ℝ)+ell≠0)
    (hnEll : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠ell*T) (hB : ∀x,‖p x-ell•x‖≤B) :
    let X := ActualViterboLpForcing E T
    let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT (fun u : E=>sSup (range (fun x : E=>⟪u,x⟫-(H x+((k:ℝ)/2)*‖x‖^2))))
    ∀ u : ℕ→X,Tendsto (fun n=>fderiv ℝ Ψ (u n)) atTop (𝓝 0) →
      ∃ x : X,∃ σ : ℕ→ℕ,StrictMono σ ∧ Tendsto (u∘σ) atTop (𝓝 x) ∧
        fderiv ℝ Ψ x=0 ∧
        ActualViterboHamiltonianCurve (fun v=>J (p v)) T (actualViterboPeriodicInverse J (k:ℝ) T x) ∧
        ∀ b : ℝ,Tendsto (fun n=>Ψ (u n)) atTop (𝓝 b)→Ψ x=b :=
  actual_viterbo_fenchel_native_palais_smale J hJ hJi hBk T hT hnk H p hH hL ell B hA hnEll hB

#print axioms ActualViterboNativePalaisSmaleRaw
end CannasHarness.Smooth
