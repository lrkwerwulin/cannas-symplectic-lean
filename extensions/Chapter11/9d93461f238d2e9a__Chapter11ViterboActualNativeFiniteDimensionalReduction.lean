import CannasHarness.Chapter11ViterboComplementReductionCritical
import CannasHarness.Chapter11ViterboActualNativeDualDerivativeLipschitz
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! Actual finite-dimensional reduction of Viterbo's original native
dual action, with a Lipschitz minimizing graph, a C¹ reduced action
and the exact two-way ordinary Hamiltonian critical correspondence.
This does not assert that there is any nonconstant critical point. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 75000000
set_option synthInstance.maxHeartbeats 450000
noncomputable section
open Set Function Filter Topology MeasureTheory Module End
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace CannasHarness.Smooth.Ch11ViterboActualNativeFiniteDimensionalReduction
open Ch11ViterboAffineComplementMinimizer Ch11ViterboAffineMinimizerLipschitzEnvelope
open Ch11ViterboComplementReductionCritical Ch11ViterboActualNativeDualDerivativeLipschitz
open Ch11ViterboPositiveSpectralSplit Ch11ViterboActualNativePositiveSpectralSplit
open Ch11ViterboActualNativeComplementMinimizer Ch11ViterboActualFenchelHamiltonianCorrespondence
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpEndomorphism
open Ch11ViterboActualNativeDualAction Ch11ViterboActualFenchelConjugate
open Ch11ViterboActualContinuousHamiltonianCurve Ch11ViterboActualSmoothPeriodicInverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem actual_viterbo_native_fenchel_finite_dimensional_reduction
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    {L k : ℝ≥0} (hBk : L<k) (T : ℝ) (hT : 0≤T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hL : LipschitzWith L p) {ε : ℝ} (he : 0<ε) (he' : ε<1/((k:ℝ)+(L:ℝ))) :
    let X := ActualViterboLpForcing E T
    let K := actualViterboLpEndomorphism J (k:ℝ) T hT
    let G := viterboPositiveSpectralSpace K ε
    let W := actualViterboLpSpectralComplement T G
    let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT (actualViterboFenchelDual k H)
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
          (ι g:ℝ→E) =ᵐ[actualViterboPeriodMeasure T] (fun t=>p (x t)+(k:ℝ)•x t) := by
  let X := ActualViterboLpForcing E T
  let K := actualViterboLpEndomorphism J (k:ℝ) T hT
  let G := viterboPositiveSpectralSpace K ε
  let W := actualViterboLpSpectralComplement T G
  let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT (actualViterboFenchelDual k H)
  let D := fderiv ℝ Ψ
  let c := actualViterboComplementModulus k L ε
  have hc : 0<c := actual_viterbo_complement_modulus_pos he'
  letI : CompleteSpace W := actual_viterbo_native_lp_spectral_complement_complete T G
  obtain ⟨hF,hCompl,_⟩ := actual_viterbo_native_positive_spectral_split J hJ hJi (k:ℝ) T hT hn he
  have hD (u : X) : HasFDerivAt Ψ (D u) u :=
    (actual_viterbo_constructed_fenchel_dual_hasFDerivAt J hJ hJi hBk T hT hn H p hH hL u).differentiableAt.hasFDerivAt
  have hS : ViterboSubspaceSupport Ψ D W c := by
    intro u v
    exact actual_viterbo_native_dual_support_on_spectral_complement J hJ hJi hBk T hT hn
      H p hH hL he u (v:X) v.property
  have hLip : LipschitzWith ((k-L)⁻¹+‖K‖₊) D :=
    actual_viterbo_native_fenchel_dual_derivative_lipschitz J hJ hJi hBk T hT hn H p hH hL
  let m : G→W := fun g=>viterboAffineComplementMinimizer Ψ D hD W hc hS (g:X)
  let ι : G→X := fun g=>(g:X)+(m g:X)
  let Φ : G→ℝ := Ψ∘ι
  obtain ⟨hML,hΦ,hCrit,hGraph⟩ :=
    viterbo_complement_reduced_critical_bijection Ψ D hD G W hCompl hc hS hLip
  have hC1 : ContDiff ℝ 1 Φ := by
    have hg : Continuous ι := G.subtypeL.continuous.add (W.subtypeL.continuous.comp hML.continuous)
    have hDiff : fderiv ℝ Φ=(fun g=>((D (ι g)).comp G.subtypeL)) := funext fun g=>(hΦ g).fderiv
    apply contDiff_one_iff_fderiv.mpr
    refine ⟨fun g=>(hΦ g).differentiableAt,?_⟩
    rw [hDiff]
    exact (hLip.continuous.comp hg).clm_comp continuous_const
  refine ⟨hF,m,hML,hC1,?_,hΦ,hCrit,?_,?_⟩
  · intro g v
    have h := hS (ι g) (v-m g)
    have hz : D (ι g) ((v-m g:W):X)=0 :=
      (viterbo_affine_minimizer_spec Ψ D hD W hc hS (g:X)).2 _
    rw [hz,add_zero,Submodule.coe_sub] at h
    have heq : ι g+((v:X)-(m g:X))=(g:X)+(v:X) := by dsimp [ι]; abel
    rwa [heq] at h
  · intro g hg
    exact actual_viterbo_constructed_fenchel_critical_to_hamiltonian J hJ hJi hBk T hT hn
      H p hH hL (ι g) ((hCrit g).mp hg)
  · intro x hx
    obtain ⟨f,hf,hEq,hAe⟩ := actual_viterbo_constructed_fenchel_hamiltonian_to_critical
      J hJ hJi hBk T hT hn H p hH hL x hx
    obtain ⟨g,hg,hUniq⟩ := hGraph f hf
    change ι g=f at hg
    have hCrit' : fderiv ℝ Φ g=0 ↔ D (ι g)=0 := hCrit g
    have hc' : fderiv ℝ Φ g=0 := hCrit'.mpr (by rw [hg]; exact hf)
    refine ⟨g,⟨hc',?_,?_⟩,?_⟩
    · change EqOn x (actualViterboPeriodicInverse J (k:ℝ) T (ι g)) (Icc 0 T)
      rw [hg]; exact hEq
    · change (ι g:ℝ→E) =ᵐ[actualViterboPeriodMeasure T] (fun t=>p (x t)+(k:ℝ)•x t)
      rw [hg]; exact hAe
    · intro g' hg'
      exact hUniq g' (Lp.ext (hg'.2.2.trans hAe.symm))

#print axioms actual_viterbo_native_fenchel_finite_dimensional_reduction
end CannasHarness.Smooth.Ch11ViterboActualNativeFiniteDimensionalReduction
