import CannasHarness.Chapter11ViterboActualNativeFiniteDimensionalReduction

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 450000
noncomputable section
open Set Function Filter Topology MeasureTheory Module End
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace CannasHarness.Smooth
open Ch11ViterboActualNativeFiniteDimensionalReduction
open Ch11ViterboAffineComplementMinimizer Ch11ViterboAffineMinimizerLipschitzEnvelope
open Ch11ViterboComplementReductionCritical Ch11ViterboActualNativeDualDerivativeLipschitz
open Ch11ViterboPositiveSpectralSplit Ch11ViterboActualNativePositiveSpectralSplit
open Ch11ViterboActualNativeComplementMinimizer Ch11ViterboActualFenchelHamiltonianCorrespondence
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpEndomorphism
open Ch11ViterboActualNativeDualAction Ch11ViterboActualFenchelConjugate
open Ch11ViterboActualContinuousHamiltonianCurve Ch11ViterboActualSmoothPeriodicInverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem ActualViterboNativeFiniteDimensionalReductionRaw
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    {L k : ℝ≥0} (hBk : L<k) (T : ℝ) (hT : 0≤T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hL : LipschitzWith L p) {ε : ℝ} (he : 0<ε) (he' : ε<1/((k:ℝ)+(L:ℝ))) :
    let X := ActualViterboLpForcing E T
    let K := actualViterboLpEndomorphism J (k:ℝ) T hT
    let G := ⨆ a : {a : ℝ // ε<a ∧ HasEigenvalue K.toLinearMap a}, eigenspace K.toLinearMap a.val
    let W := actualViterboLpSpectralComplement T G
    let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT (fun u : E=>sSup (range (fun x : E=>⟪u,x⟫-(H x+((k:ℝ)/2)*‖x‖^2))))
    let c := actualViterboComplementModulus k L ε
    FiniteDimensional ℝ G ∧ ∃ m : G→W,
      let ι : G→X := fun g=>(g:X)+(m g:X)
      let Φ : G→ℝ := Ψ∘ι
      LipschitzWith (viterboMinimizerLipschitzConstant ((k-L)⁻¹+‖K‖₊) c
        (actual_viterbo_complement_modulus_pos he')) m ∧ ContDiff ℝ 1 Φ ∧
      (∀ g : G,∀ v : W, Ψ (ι g)+c*‖v-m g‖^2≤Ψ ((g:X)+(v:X))) ∧
      (∀ g : G,HasFDerivAt Φ ((fderiv ℝ Ψ (ι g)).comp G.subtypeL) g) ∧
      (∀ g : G,fderiv ℝ Φ g=0 ↔ fderiv ℝ Ψ (ι g)=0) ∧
      (∀ g : G,fderiv ℝ Φ g=0 →
        ActualViterboHamiltonianCurve (fun x=>J (p x)) T (actualViterboPeriodicInverse J (k:ℝ) T (ι g))) ∧
      ∀ x : ℝ→E,ActualViterboHamiltonianCurve (fun v=>J (p v)) T x →
        ∃! g : G, fderiv ℝ Φ g=0 ∧
          EqOn x (actualViterboPeriodicInverse J (k:ℝ) T (ι g)) (Icc 0 T) ∧
          (ι g:ℝ→E) =ᵐ[actualViterboPeriodMeasure T] (fun t=>p (x t)+(k:ℝ)•x t) :=
  actual_viterbo_native_fenchel_finite_dimensional_reduction J hJ hJi hBk T hT hn H p hH hL he he'

#print axioms ActualViterboNativeFiniteDimensionalReductionRaw
end CannasHarness.Smooth
