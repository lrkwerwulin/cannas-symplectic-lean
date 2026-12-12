import CannasHarness.Chapter11ViterboActualReducedPalaisSmale

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 420000
noncomputable section
open Set Function Filter Topology MeasureTheory Module End
open scoped RealInnerProductSpace NNReal ENNReal

namespace CannasHarness.Smooth
open Ch11ViterboActualReducedPalaisSmale
open Ch11ViterboActualNativePalaisSmale Ch11ViterboActualNativeFiniteDimensionalReduction
open Ch11ViterboActualNativePositiveSpectralSplit Ch11ViterboPositiveSpectralSplit
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpEndomorphism
open Ch11ViterboActualNativeDualAction Ch11ViterboActualFenchelConjugate
open Ch11ViterboActualNativeComplementMinimizer Ch11ViterboAffineComplementMinimizer
open Ch11ViterboActualFenchelHamiltonianCorrespondence
open Ch11ViterboActualContinuousHamiltonianCurve Ch11ViterboActualSmoothPeriodicInverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem ActualViterboNativeReducedPalaisSmaleRaw
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    {L k : ℝ≥0} (hBk : L<k) (T : ℝ) (hT : 0≤T)
    (hnk : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hL : LipschitzWith L p) (ell B : ℝ) (hA : (k:ℝ)+ell≠0)
    (hnEll : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠ell*T) (hB : ∀x,‖p x-ell•x‖≤B)
    {ε : ℝ} (he : 0<ε) (he' : ε<1/((k:ℝ)+(L:ℝ))) :
    let X := ActualViterboLpForcing E T
    let K := actualViterboLpEndomorphism J (k:ℝ) T hT
    let G := viterboPositiveSpectralSpace K ε
    let W := actualViterboLpSpectralComplement T G
    let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT (fun u : E=>sSup (range (fun x : E=>⟪u,x⟫-(H x+((k:ℝ)/2)*‖x‖^2))))
    ∃ m : G→W,
      let j : G→X := fun g=>(g:X)+(m g:X)
      let Φ : G→ℝ := Ψ∘j
      ContDiff ℝ 1 Φ ∧
      (∀g : G, fderiv ℝ Φ g=0 ↔ fderiv ℝ Ψ (j g)=0) ∧
      ∀ g : ℕ→G,Tendsto (fun n=>fderiv ℝ Φ (g n)) atTop (𝓝 0) →
        ∃ x : G,∃ σ : ℕ→ℕ,StrictMono σ ∧ Tendsto (g∘σ) atTop (𝓝 x) ∧ fderiv ℝ Φ x=0 ∧
          ActualViterboHamiltonianCurve (fun v=>J (p v)) T (actualViterboPeriodicInverse J (k:ℝ) T (j x)) ∧
          ∀ b : ℝ,Tendsto (fun n=>Φ (g n)) atTop (𝓝 b)→Φ x=b :=
  actual_viterbo_reduced_fenchel_palais_smale J hJ hJi hBk T hT hnk H p hH hL ell B hA hnEll hB he he'

#print axioms ActualViterboNativeReducedPalaisSmaleRaw
end CannasHarness.Smooth
