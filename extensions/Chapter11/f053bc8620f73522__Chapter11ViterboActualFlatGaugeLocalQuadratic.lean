import CannasHarness.Chapter11ViterboActualReducedLocalQuadratic
import CannasHarness.Chapter11ViterboActualFlatGaugeHamiltonian

/-! Application to the actual homogeneous radial gauge on its
genuine central ball. No supplied local-flatness radius remains. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 340000
noncomputable section
open Set Function Filter Topology Metric MeasureTheory Module
open scoped RealInnerProductSpace NNReal ENNReal ContDiff Manifold

namespace CannasHarness.Smooth.Ch11ViterboActualFlatGaugeLocalQuadratic
open Ch11ViterboActualReducedLocalQuadratic Ch11ViterboActualFlatGaugeHamiltonian
open Ch11ViterboActualSphereGauge Ch11ViterboActualHomogeneousGaugeGradient
open Ch11ViterboActualSmoothPlateauProfile
open Ch11ViterboActualGaugeGradientLipschitz
open Ch11ViterboActualNativePositiveSpectralSplit Ch11ViterboPositiveSpectralSplit
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpEndomorphism
open Ch11ViterboActualLpCompactSymmetric Ch11ViterboActualNativeDualAction
open Ch11ViterboActualFenchelConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E=n+1)]
local notation "S" => Metric.sphere (0:E) 1
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IV" => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))

theorem actual_viterbo_true_flat_gauge_central_ball
    (r : S→ℝ) (hr : ∀p,0<r p) (hR : ContMDiff IV IR ∞ r) (a : ℝ) :
    ∃ b : ℝ, 0<b ∧ ∀ x : E, ‖x‖≤b →
      actualViterboFlatGaugeHamiltonian r a x=0 ∧ actualViterboFlatGaugeGradient r a x=0 := by
  let g := actualViterboSphereGauge r
  have hg : Continuous g := (actual_viterbo_gauge_contDiff_one r hr hR).continuous
  have hOpen : IsOpen {x : E | g x<1} := isOpen_lt hg continuous_const
  have h0 : (0:E)∈{x : E | g x<1} := by simp [g,actualViterboSphereGauge]
  obtain ⟨b,hb,hbs⟩ := Metric.isOpen_iff.mp hOpen (0:E) h0
  refine ⟨b/2,half_pos hb,?_⟩
  intro x hx
  have hG : g x<1 := hbs (by rw [Metric.mem_ball,dist_zero_right]; linarith only [hx,hb])
  exact ⟨actual_viterbo_flat_profile_zero a hG.le,
    by rw [actualViterboFlatGaugeGradient,actual_viterbo_ramp_zero hG.le,mul_zero,zero_smul]⟩

theorem actual_viterbo_true_flat_gauge_reduced_local_quadratic
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    (r : S→ℝ) (hr : ∀p,0<r p) (hR : ContMDiff IV IR ∞ r) (a : ℝ)
    {L k : ℝ≥0} (hK : L<k) (hL : LipschitzWith L (actualViterboFlatGaugeGradient r a))
    (T : ℝ) (hT : 0≤T) (hn : ∀j : ℤ,(j:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    {ε : ℝ} (he : 0<ε) (he' : ε<1/((k:ℝ)+(L:ℝ))) :
    let X := ActualViterboLpForcing E T
    let K := actualViterboLpEndomorphism J (k:ℝ) T hT
    let G := viterboPositiveSpectralSpace K ε
    let W := actualViterboLpSpectralComplement T G
    let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT
      (actualViterboFenchelDual k (actualViterboFlatGaugeHamiltonian r a))
    ∀ m : G→W, (∀ g : G, ∀ w : W, Ψ ((g:X)+(m g:X))≤Ψ ((g:X)+(w:X))) →
      ∃ η : ℝ,0<η ∧ ∀ g : G,‖g‖≤η→m g=0 ∧
        Ψ ((g:X)+(m g:X))= -(1/2:ℝ)*actualViterboLpPairing T (K (g:X)) (g:X)+(1/(2*(k:ℝ)))*‖g‖^2 := by
  obtain ⟨b,hb,hFlat⟩ := actual_viterbo_true_flat_gauge_central_ball r hr hR a
  exact actual_viterbo_native_reduced_action_quadratic_in_flat_neighborhood J hJ hJi hK T hT hn
    _ _ (actual_viterbo_flat_gauge_hamiltonian_hasFDerivAt r hr hR a) hL he he' hb hFlat

#print axioms actual_viterbo_true_flat_gauge_central_ball
#print axioms actual_viterbo_true_flat_gauge_reduced_local_quadratic
end CannasHarness.Smooth.Ch11ViterboActualFlatGaugeLocalQuadratic

