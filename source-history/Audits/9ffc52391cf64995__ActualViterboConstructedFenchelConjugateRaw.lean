import CannasHarness.Chapter11ViterboActualFenchelHamiltonianCorrespondence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 70000000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal RealInnerProductSpace

namespace CannasHarness.Smooth
open Ch11ViterboActualShiftedGradientInverse Ch11ViterboActualStrongShiftTaylor
open Ch11ViterboActualFenchelConjugate Ch11ViterboActualNativeDualAction
open Ch11ViterboActualFenchelHamiltonianCorrespondence
open Ch11ViterboActualContinuousHamiltonianCurve
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualSmoothPeriodicInverse
open Ch11ViterboActualLpIntegralPotential Ch11ViterboActualLpDualQuadratic
open Ch11ViterboActualLpEndomorphism Ch11ViterboActualLpCompactSymmetric
open Ch11ViterboActualFullLpIntegralSymmetry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem ActualViterboConstructedFenchelConjugateRaw {L k : ℝ≥0} (hBk : L<k)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hL : LipschitzWith L p) :
    let P := actualViterboShiftInverse hBk p hL
    let Q := fun x => p x+(k:ℝ)•x
    let F := fun x : E => H x+((k:ℝ)/2)*‖x‖^2
    let G := fun u : E => sSup (range (fun x : E => ⟪u,x⟫-F x))
    LeftInverse P Q ∧ RightInverse P Q ∧ LipschitzWith ((k-L)⁻¹) P ∧
    ∀ u : E, IsGreatest (range (fun x : E => ⟪u,x⟫-F x)) (⟪u,P u⟫-F (P u)) ∧
      HasFDerivAt G (innerSL ℝ (P u)) u ∧
      ∀ v : E, G u+⟪P u,v⟫+(1/(2*((k:ℝ)+(L:ℝ))))*‖v‖^2≤G (u+v) :=
  ⟨actual_viterbo_shift_actual_left_inverse hBk p hL,
    actual_viterbo_shift_actual_right_inverse hBk p hL,
    actual_viterbo_shift_inverse_lipschitz hBk p hL,
    fun u => ⟨actual_viterbo_fenchel_values_isGreatest hBk H p hH hL u,
      actual_viterbo_fenchel_dual_hasFDerivAt hBk H p hH hL u,
      actual_viterbo_fenchel_dual_strong_support hBk H p hH hL u⟩⟩

theorem ActualViterboConstructedFenchelHamiltonianRaw (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    {L k : ℝ≥0} (hBk : L<k) (T : ℝ) (hT : 0≤T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hL : LipschitzWith L p) :
    let μ : Measure ℝ := volume.restrict (Ioc 0 T)
    let F := fun x : E => H x+((k:ℝ)/2)*‖x‖^2
    let G := fun u : E => sSup (range (fun x : E => ⟪u,x⟫-F x))
    let N := actualViterboNativeLpGradient T (actualViterboShiftInverse hBk p hL)
      (actual_viterbo_shift_inverse_lipschitz hBk p hL)
    let K := actualViterboLpEndomorphism J (k:ℝ) T hT
    let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT G
    (∀ u v : Lp E 2 μ,
      actualViterboIntegralPotential T G u+actualViterboLpPairing T (N u) v+
        (1/(2*((k:ℝ)+(L:ℝ))))*‖v‖^2≤actualViterboIntegralPotential T G (u+v)) ∧
    (∀ f : Lp E 2 μ,HasFDerivAt Ψ (actualViterboLpPairingCLM T (N f-K f)) f) ∧
    (∀ f : Lp E 2 μ, fderiv ℝ Ψ f=0 →
      ActualViterboHamiltonianCurve (fun x=>J (p x)) T (actualViterboPeriodicInverse J (k:ℝ) T f)) ∧
    ∀ x : ℝ→E,ActualViterboHamiltonianCurve (fun x=>J (p x)) T x →
      ∃! f : Lp E 2 μ, fderiv ℝ Ψ f=0 ∧
        EqOn x (actualViterboPeriodicInverse J (k:ℝ) T f) (Icc 0 T) ∧
        (f : ℝ→E) =ᵐ[μ] (fun t=>p (x t)+(k:ℝ)•x t) := by
  refine ⟨actual_viterbo_fenchel_integral_strong_support hBk T H p hH hL,
    actual_viterbo_constructed_fenchel_dual_hasFDerivAt J hJ hJi hBk T hT hn H p hH hL,
    actual_viterbo_constructed_fenchel_critical_to_hamiltonian J hJ hJi hBk T hT hn H p hH hL,?_⟩
  intro x hx
  obtain ⟨f,hf,hEq,hAe⟩ := actual_viterbo_constructed_fenchel_hamiltonian_to_critical
    J hJ hJi hBk T hT hn H p hH hL x hx
  refine ⟨f,⟨hf,hEq,hAe⟩,?_⟩
  intro g hg
  exact Lp.ext (hg.2.2.trans hAe.symm)

#print axioms ActualViterboConstructedFenchelConjugateRaw
#print axioms ActualViterboConstructedFenchelHamiltonianRaw
end CannasHarness.Smooth
