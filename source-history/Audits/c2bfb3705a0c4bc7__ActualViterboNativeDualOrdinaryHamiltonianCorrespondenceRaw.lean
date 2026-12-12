import CannasHarness.Chapter11ViterboActualCriticalHamiltonianCorrespondence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal NNReal RealInnerProductSpace
namespace CannasHarness.Smooth
open Ch11ViterboActualNativeDualAction Ch11ViterboActualPeriodicLpRepresentative
open Ch11ViterboActualContinuousHamiltonianCurve Ch11ViterboActualCriticalHamiltonianCorrespondence
open Ch11ViterboActualSmoothPeriodicInverse Ch11ViterboActualLpEndomorphism
open Ch11ViterboActualLpDualQuadratic Ch11ViterboActualLpIntegralPotential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem ActualViterboNativeDualOrdinaryHamiltonianCorrespondenceRaw
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    (k T : ℝ) (hT : 0≤T) (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T)
    (G : E→ℝ) (p Q : E→E) (hG : ∀x,HasFDerivAt G (innerSL ℝ (p x)) x)
    {L : ℝ≥0} (hL : LipschitzWith L p) (hQ : Continuous Q)
    (hQP : LeftInverse Q p) (hPQ : LeftInverse p Q) :
    let μ : Measure ℝ := volume.restrict (Ioc 0 T)
    let Ψ := actualViterboNativeDualAction J k T hT G
    let Z := actualViterboShiftedHamiltonianVelocity J k Q
    (∀ f : Lp E 2 μ,
      HasFDerivAt Ψ
        (actualViterboLpPairingCLM T
          (actualViterboNativeLpGradient T p hL f-actualViterboLpEndomorphism J k T hT f)) f) ∧
    (∀ f : Lp E 2 μ,
      let x := actualViterboPeriodicInverse J k T f
      fderiv ℝ Ψ f=0 ↔ ActualViterboHamiltonianCurve Z T x ∧
        (f : ℝ→E) =ᵐ[μ] (fun t=>Q (x t))) ∧
    ∀ x : ℝ→E,ActualViterboHamiltonianCurve Z T x →
      ∃! f : Lp E 2 μ, fderiv ℝ Ψ f=0 ∧
        EqOn x (actualViterboPeriodicInverse J k T f) (Icc 0 T) ∧
        (f : ℝ→E) =ᵐ[μ] (fun t=>Q (x t)) := by
  refine ⟨actual_viterbo_native_dual_hasFDerivAt J hJ hJi k T hT hn G p hG hL,?_,?_⟩
  · intro f
    constructor
    · exact actual_viterbo_dual_critical_to_ordinary_hamiltonian J hJ hJi k T hT hn G p Q hG hL hQ hQP f
    · rintro ⟨_,hAe⟩
      apply (actual_viterbo_native_dual_critical_ae_equation J hJ hJi k T hT hn G p hG hL f).mpr
      filter_upwards [hAe] with t ht
      change p (f t)=actualViterboPeriodicInverse J k T f t
      rw [ht,hPQ]
  · intro x hx
    obtain ⟨f,hf,hEq,hAe⟩ := actual_viterbo_ordinary_hamiltonian_to_dual_critical
      J hJ hJi k T hT hn G p Q hG hL hQ hPQ x hx
    refine ⟨f,⟨hf,hEq,hAe⟩,?_⟩
    intro g hg
    exact Lp.ext (hg.2.2.trans hAe.symm)

#print axioms ActualViterboNativeDualOrdinaryHamiltonianCorrespondenceRaw
end CannasHarness.Smooth

