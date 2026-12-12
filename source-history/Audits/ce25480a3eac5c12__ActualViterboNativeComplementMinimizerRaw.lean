import CannasHarness.Chapter11ViterboActualNativeComplementMinimizer

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Set Function Filter Topology MeasureTheory Module End
open scoped RealInnerProductSpace NNReal ENNReal

namespace CannasHarness.Smooth
open Ch11ViterboPositiveSpectralSplit Ch11ViterboActualNativePositiveSpectralSplit
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpEndomorphism
open Ch11ViterboActualNativeDualAction Ch11ViterboActualNativeComplementMinimizer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem ActualViterboNativeComplementMinimizerRaw
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    {L k : ℝ≥0} (hBk : L<k) (T : ℝ) (hT : 0≤T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hL : LipschitzWith L p) {ε : ℝ} (he : 0<ε) (he' : ε<1/((k:ℝ)+(L:ℝ))) :
    let K := actualViterboLpEndomorphism J (k:ℝ) T hT
    let G := ⨆ a : {a : ℝ // ε<a ∧ HasEigenvalue K.toLinearMap a}, eigenspace K.toLinearMap a.val
    let W := actualViterboLpSpectralComplement T G
    let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT
      (fun u : E=>sSup (range (fun x : E=>⟪u,x⟫-(H x+((k:ℝ)/2)*‖x‖^2))))
    ∃! m : ActualViterboLpForcing E T→W, ∀ g : ActualViterboLpForcing E T,
      (∀ v : W, Ψ (g+(m g:ActualViterboLpForcing E T))+
        (1/(2*((k:ℝ)+(L:ℝ)))-ε/2)*‖v-m g‖^2≤Ψ (g+(v:ActualViterboLpForcing E T))) ∧
      (∀ v : W, fderiv ℝ Ψ (g+(m g:ActualViterboLpForcing E T)) (v:ActualViterboLpForcing E T)=0) :=
  actual_viterbo_native_fenchel_affine_minimizer_exists_unique J hJ hJi hBk T hT hn H p hH hL he he'

#print axioms ActualViterboNativeComplementMinimizerRaw
end CannasHarness.Smooth
