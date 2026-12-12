import CannasHarness.Chapter11ViterboActualNativePositiveSpectralSplit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 500000
noncomputable section
open Set Function Filter Topology MeasureTheory Module End
open scoped RealInnerProductSpace NNReal ENNReal

namespace CannasHarness.Smooth
open Ch11ViterboPositiveSpectralSplit Ch11ViterboActualNativePositiveSpectralSplit
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpEndomorphism
open Ch11ViterboActualLpCompactSymmetric Ch11ViterboActualNativeDualAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem ActualViterboNativePositiveSpectralActionRaw
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    (k T : ℝ) (hT : 0≤T) (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T)
    {ε : ℝ} (he : 0<ε) :
    let K := actualViterboLpEndomorphism J k T hT
    let G := ⨆ a : {a : ℝ // ε<a ∧ HasEigenvalue K.toLinearMap a}, eigenspace K.toLinearMap a.val
    let W := actualViterboLpSpectralComplement T G
    FiniteDimensional ℝ G ∧ IsCompl G W ∧
      (∀u∈G,K u∈G) ∧ (∀u∈W,K u∈W) ∧
      (∀u∈W,actualViterboLpPairing T (K u) u≤ε*‖u‖^2) :=
  actual_viterbo_native_positive_spectral_split J hJ hJi k T hT hn he

theorem ActualViterboNativeStrongSpectralComplementRaw
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    {L k : ℝ≥0} (hBk : L<k) (T : ℝ) (hT : 0≤T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hL : LipschitzWith L p) {ε : ℝ} (he : 0<ε) :
    let μ : Measure ℝ := volume.restrict (Ioc 0 T)
    let K := actualViterboLpEndomorphism J (k:ℝ) T hT
    let G := ⨆ a : {a : ℝ // ε<a ∧ HasEigenvalue K.toLinearMap a},eigenspace K.toLinearMap a.val
    let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT
      (fun u : E=>sSup (range (fun x : E=>⟪u,x⟫-(H x+((k:ℝ)/2)*‖x‖^2))))
    ∀ u v : Lp E 2 μ,(∀ w∈G,actualViterboLpPairing T w v=0) →
      Ψ u+(fderiv ℝ Ψ u) v+(1/(2*((k:ℝ)+(L:ℝ)))-ε/2)*‖v‖^2≤Ψ (u+v) := by
  intro μ K G Ψ u v hv
  exact actual_viterbo_native_dual_support_on_spectral_complement J hJ hJi hBk T hT hn H p hH hL he u v
    ((actual_viterbo_lp_spectral_complement_mem T G v).mpr hv)

#print axioms ActualViterboNativePositiveSpectralActionRaw
#print axioms ActualViterboNativeStrongSpectralComplementRaw
end CannasHarness.Smooth
