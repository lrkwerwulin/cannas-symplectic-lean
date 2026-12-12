import CannasHarness.Chapter11ViterboAffineComplementMinimizer
import CannasHarness.Chapter11ViterboActualNativePositiveSpectralSplit

/-! The minimizer on the affine complement of Viterbo's actual spectral
space is now constructed for the genuine Fenchel dual action. The
conclusion includes exact projected stationarity and quantitative gap. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 75000000
set_option synthInstance.maxHeartbeats 450000
noncomputable section
open Set Function Filter Topology MeasureTheory Module End
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace CannasHarness.Smooth.Ch11ViterboActualNativeComplementMinimizer
open Ch11ViterboAffineComplementMinimizer Ch11ViterboPositiveSpectralSplit
open Ch11ViterboActualNativePositiveSpectralSplit Ch11ViterboActualFenchelHamiltonianCorrespondence
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpEndomorphism
open Ch11ViterboActualNativeDualAction Ch11ViterboActualFenchelConjugate

def actualViterboComplementModulus (k L : ℝ≥0) (ε : ℝ) : ℝ :=
  1/(2*((k:ℝ)+(L:ℝ)))-ε/2

theorem actual_viterbo_complement_modulus_pos {k L : ℝ≥0} {ε : ℝ}
    (he : ε<1/((k:ℝ)+(L:ℝ))) : 0<actualViterboComplementModulus k L ε := by
  have h := div_lt_div_of_pos_right he (show (0:ℝ)<2 by norm_num)
  rw [div_div,mul_comm ((k:ℝ)+(L:ℝ)) 2] at h
  exact sub_pos.mpr h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem actual_viterbo_native_fenchel_affine_minimizer_exists_unique
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    {L k : ℝ≥0} (hBk : L<k) (T : ℝ) (hT : 0≤T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hL : LipschitzWith L p) {ε : ℝ} (he : 0<ε) (he' : ε<1/((k:ℝ)+(L:ℝ))) :
    let X := ActualViterboLpForcing E T
    let K := actualViterboLpEndomorphism J (k:ℝ) T hT
    let W := actualViterboLpSpectralComplement T (viterboPositiveSpectralSpace K ε)
    let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT (actualViterboFenchelDual k H)
    ∃! m : X→W, ∀ g : X,
      (∀ v : W, Ψ (g+(m g:X))+actualViterboComplementModulus k L ε*‖v-m g‖^2≤Ψ (g+(v:X))) ∧
      (∀ v : W, fderiv ℝ Ψ (g+(m g:X)) (v:X)=0) := by
  let X := ActualViterboLpForcing E T
  let K := actualViterboLpEndomorphism J (k:ℝ) T hT
  let G := viterboPositiveSpectralSpace K ε
  let W := actualViterboLpSpectralComplement T G
  let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT (actualViterboFenchelDual k H)
  let D := fderiv ℝ Ψ
  let c := actualViterboComplementModulus k L ε
  letI : CompleteSpace W := actual_viterbo_native_lp_spectral_complement_complete T G
  have hc : 0<c := actual_viterbo_complement_modulus_pos he'
  have hD (u : X) : HasFDerivAt Ψ (D u) u :=
    (actual_viterbo_constructed_fenchel_dual_hasFDerivAt J hJ hJi hBk T hT hn H p hH hL u).differentiableAt.hasFDerivAt
  have hS : ViterboSubspaceSupport Ψ D W c := by
    intro u v
    exact actual_viterbo_native_dual_support_on_spectral_complement J hJ hJi hBk T hT hn
      H p hH hL he u (v:X) v.property
  let m : X→W := viterboAffineComplementMinimizer Ψ D hD W hc hS
  have h0 (g : X) (v : W) : D (g+(m g:X)) (v:X)=0 :=
    (viterbo_affine_minimizer_spec Ψ D hD W hc hS g).2 v
  change ∃! m : X→W, ∀ g : X,
    (∀ v : W, Ψ (g+(m g:X))+c*‖v-m g‖^2≤Ψ (g+(v:X))) ∧ (∀ v : W, D (g+(m g:X)) (v:X)=0)
  refine ⟨m,fun g=>⟨?_,h0 g⟩,?_⟩
  · intro v
    have h := hS (g+(m g:X)) (v-m g)
    rw [h0,add_zero,Submodule.coe_sub] at h
    have heq : g+(m g:X)+((v:X)-(m g:X))=g+(v:X) := by abel
    rwa [heq] at h
  · intro m' hm'
    funext g
    exact (viterbo_affine_critical_eq_minimizer Ψ D hD W hc hS g (m' g)).mp (hm' g).2

#print axioms actual_viterbo_complement_modulus_pos
#print axioms actual_viterbo_native_fenchel_affine_minimizer_exists_unique
end CannasHarness.Smooth.Ch11ViterboActualNativeComplementMinimizer
