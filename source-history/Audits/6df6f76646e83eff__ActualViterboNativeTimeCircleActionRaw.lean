import CannasHarness.Chapter11ViterboActualNativeTimeShiftEquivariance

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Set Function Filter Topology MeasureTheory Module End
open scoped RealInnerProductSpace NNReal ENNReal

namespace CannasHarness.Smooth
open Ch11ViterboActualNativePeriodicTimeShift Ch11ViterboActualNativeTimeShiftEquivariance
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpEndomorphism
open Ch11ViterboActualNativeDualAction Ch11ViterboActualNativePositiveSpectralSplit
open Ch11ViterboActualFenchelConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem ActualViterboNativeTimeCircleActionRaw (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (k T : ℝ) (hT : 0<T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T) (a b : AddCircle T)
    (u : ActualViterboLpForcing E T) (ε : ℝ) :
    let K := actualViterboLpEndomorphism J k T hT.le
    let G := ⨆ q : {x : ℝ // ε<x ∧ HasEigenvalue K.toLinearMap x}, eigenspace K.toLinearMap q.val
    let W := actualViterboLpSpectralComplement T G
    let S : AddCircle T→ActualViterboLpForcing E T→ₗᵢ[ℝ]ActualViterboLpForcing E T :=
      actualViterboNativeTimeShift T hT
    S 0 u=u ∧ S (a+b) u=S a (S b u) ∧ K (S a u)=S a (K u) ∧
      (∀v∈G,S a v∈G) ∧ (∀v∈W,S a v∈W) :=
  ⟨actual_viterbo_native_time_shift_zero T hT u,actual_viterbo_native_time_shift_add T hT a b u,
    actual_viterbo_native_period_endomorphism_time_shift J hJ k T hT hn a u,
    actual_viterbo_native_time_shift_preserves_spectral_summands J hJ k T hT hn a ε⟩

theorem ActualViterboNativeTimeCircleFenchelActionRaw (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v)
    {L k : ℝ≥0} (hBk : L<k) (T : ℝ) (hT : 0<T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hL : LipschitzWith L p) (a : AddCircle T) (u : ActualViterboLpForcing E T) :
    let G := fun u : E=>sSup (range (fun x : E=>⟪u,x⟫-(H x+((k:ℝ)/2)*‖x‖^2)))
    let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT.le G
    Ψ (actualViterboNativeTimeShift T hT a u)=Ψ u := by
  have hC : Continuous (actualViterboFenchelDual k H) :=
    continuous_iff_continuousAt.mpr fun v=>(actual_viterbo_fenchel_dual_hasFDerivAt hBk H p hH hL v).continuousAt
  exact actual_viterbo_native_time_shift_preserves_action J hJ (k:ℝ) T hT hn a _ hC u

#print axioms ActualViterboNativeTimeCircleActionRaw
#print axioms ActualViterboNativeTimeCircleFenchelActionRaw
end CannasHarness.Smooth
