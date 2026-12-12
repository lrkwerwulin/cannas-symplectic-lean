import CannasHarness.Chapter11ViterboActualCircleEquivariantReduction

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 450000
noncomputable section
open Set Function Filter Topology MeasureTheory Module End
open scoped RealInnerProductSpace NNReal ENNReal

namespace CannasHarness.Smooth
open Ch11ViterboActualCircleEquivariantReduction
open Ch11ViterboActualNativePeriodicTimeShift Ch11ViterboActualNativeTimeShiftEquivariance
open Ch11ViterboActualSpectralCircleContinuity Ch11ViterboActualNativeFiniteDimensionalReduction
open Ch11ViterboPositiveSpectralSplit Ch11ViterboActualNativePositiveSpectralSplit
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpEndomorphism
open Ch11ViterboActualNativeDualAction Ch11ViterboActualFenchelConjugate
open Ch11ViterboActualNativeComplementMinimizer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem ActualViterboContinuousTimeCircleOnG
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (k T : ℝ) (hT : 0<T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T) {ε : ℝ} (he : 0<ε) :
    let G := actualViterboCircleG J k T hT ε
    let S := actualViterboCircleActG J hJ k T hT hn ε
    (∀ g : G,S 0 g=g) ∧ (∀ a b : AddCircle T,∀ g : G,S (a+b) g=S a (S b g)) ∧
      Continuous (fun z : AddCircle T×G=>S z.1 z.2) :=
  actual_viterbo_circle_actG_laws_and_continuous J hJ k T hT hn he

variable [FiniteDimensional ℝ E]

theorem ActualViterboCircleEquivariantReductionRaw (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    {L k : ℝ≥0} (hBk : L<k) (T : ℝ) (hT : 0<T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hL : LipschitzWith L p) {ε : ℝ} (he : 0<ε) (he' : ε<1/((k:ℝ)+(L:ℝ))) :
    let X := ActualViterboLpForcing E T
    let G := actualViterboCircleG J k T hT ε
    let W := actualViterboCircleW J k T hT ε
    let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT.le (fun u : E=>sSup (range (fun x : E=>⟪u,x⟫-(H x+((k:ℝ)/2)*‖x‖^2))))
    let SG := actualViterboCircleActG J hJ k T hT hn ε
    let SW := actualViterboCircleActW J hJ k T hT hn ε
    ∃ m : G→W, let j : G→X := fun g=>(g:X)+(m g:X)
      let Φ : G→ℝ := Ψ∘j
      ContDiff ℝ 1 Φ ∧ (∀g : G,fderiv ℝ Φ g=0 ↔ fderiv ℝ Ψ (j g)=0) ∧
      ∀ a : AddCircle T,∀g : G,m (SG a g)=SW a (m g) ∧ Φ (SG a g)=Φ g :=
  actual_viterbo_native_reduced_fenchel_time_equivariant J hJ hJi hBk T hT hn H p hH hL he he'

#print axioms ActualViterboContinuousTimeCircleOnG
#print axioms ActualViterboCircleEquivariantReductionRaw
end CannasHarness.Smooth
