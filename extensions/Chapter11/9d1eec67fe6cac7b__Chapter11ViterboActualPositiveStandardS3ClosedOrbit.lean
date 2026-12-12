import CannasHarness.Chapter11ViterboActualLinkedPositiveCritical
import CannasHarness.Chapter11ViterboActualHomogeneousTailAlternative
import CannasHarness.Chapter11ViterboActualFlatGaugeLocalQuadratic
import CannasHarness.Chapter11ViterboActualConstantCriticalValue

/-! Closed Reeb orbit for a smooth positive conformal multiple of
the standard contact form on the actual round S³. The true smooth
flat profile itself is used, including its nonlinear homogeneous
tail; neither the existence of a nonzero critical point, nor the
Palais–Smale property, nor a supplied period is assumed. This is
not a theorem for arbitrary contact structures on S³. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 550000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal ContDiff Manifold RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualPositiveStandardS3ClosedOrbit
open Ch11ActualStandardS3Radial Ch11ActualPositiveSphereRadialGraph Ch11ActualRadialLiouville
open Ch11ViterboActualR4ComplexStructure Ch11ViterboActualSphereGauge
open Ch11ViterboActualHomogeneousGaugeGradient Ch11ViterboActualGaugeGradientLipschitz
open Ch11ViterboActualFlatGaugeHamiltonian Ch11ViterboActualFlatGaugeLocalQuadratic
open Ch11ViterboActualFlatProfileLowerBound Ch11ViterboActualFlatProfileReeb
open Ch11ViterboActualNonlinearTailPalaisSmale Ch11ViterboActualHomogeneousTailAlternative
open Ch11ViterboActualLpIntegralPotential Ch11ViterboActualNativeDualAction Ch11ViterboActualShiftedLpAsymptotic
open Ch11ViterboActualShiftedGradientInverse Ch11ViterboActualFenchelConjugate
open Ch11ViterboActualNonresonantHamiltonianCutoff
open Ch11ViterboActualFenchelHamiltonianCorrespondence Ch11ViterboActualReducedLipschitzPS
open Ch11ViterboActualConstantCriticalValue Ch11ViterboActualLinkedPositiveCritical
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpEndomorphism
open Ch11ViterboActualSmoothPeriodicInverse Ch11ViterboActualContinuousHamiltonianCurve
open Ch10GrayNativeContactCoordinates Ch27NativePullback
local notation "IS" => 𝓘(ℝ,E₃)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "J" => actualViterboStandardJ

theorem actual_viterbo_positive_conformal_standard_S3_closed_reeb_orbit
    (f : NativeWeinsteinS3→ℝ) (hf : ContMDiff IS IR ∞ f) (hfpos : ∀q,0<f q)
    (R : SmoothVectorField E₃ NativeWeinsteinS3)
    (hR : IsReebVectorField (fun q=>f q•actualWeinsteinStandardAlphaS3 q) R) :
    ∃ (P : ℝ) (γ : ℝ→NativeWeinsteinS3),
      0<P ∧ ContMDiff IR IS ∞ γ ∧ Periodic γ P ∧ ∀t,mfderiv IR IS γ t (1:ℝ)=R.atPoint (γ t) := by
  obtain ⟨r,hr,hp,_,_,_,_,hAlpha,_⟩ := actual_weinstein_S3_conformal_contact_type f hf hfpos
  have hR' : IsReebVectorField (Form.pullback (E:=E₃) (actualWeinsteinSphereRadialGraph r)
      (actualWeinsteinLiouville actualWeinsteinOmegaR4)) R := by rwa [hAlpha]
  let H := actualViterboFlatGaugeHamiltonian r 1
  let p := actualViterboFlatGaugeGradient r 1
  let q : E₄→E₄ := fun x=>(1:ℝ)•actualViterboGaugeGradient r x
  obtain ⟨M,hM,hLow⟩ := actual_viterbo_flat_gauge_quadratic_lower_bound r hp hr
  let s := 1/M^2
  have hs : 0<s := one_div_pos.mpr (sq_pos_of_pos hM)
  let T := (2*Real.pi)/s
  have hT : 0<T := div_pos (mul_pos (by norm_num) Real.pi_pos) hs
  have hRatio : 2*Real.pi/T=s := by
    dsimp only [T]
    field_simp [hs.ne',Real.pi_ne_zero]
  have hTbig : 2*Real.pi/T<2*s := by rw [hRatio]; linarith only [hs]
  have hWide : ∀x,s*‖x‖^2-2≤H x := by
    intro x
    simpa only [mul_one] using hLow 1 zero_lt_one x
  have h0 : ∀x,0≤H x := (actual_viterbo_flat_gauge_minimum_zero r 1 zero_lt_one).2
  obtain ⟨b,hb,hFlat⟩ := actual_viterbo_true_flat_gauge_central_ball r hp hr 1
  obtain ⟨_,⟨L,hL⟩,⟨B,hB⟩,_⟩ := actual_viterbo_flat_gauge_gradient_good r hp hr 1
  obtain ⟨L₀,hL₀⟩ := actual_viterbo_gauge_gradient_global_lipschitz r hp hr
  have hLipq : LipschitzWith L₀ q := by
    change LipschitzWith L₀ (fun x : E₄=>(1:ℝ)•actualViterboGaugeGradient r x)
    simpa only [one_smul] using hL₀
  have hResidual : ∀x,‖p x-q x‖≤B := hB
  have hHom (c : ℝ) (hc : 0<c) (x : E₄) : q (c•x)=c•q x := by
    change (1:ℝ)•actualViterboGaugeGradient r (c•x)=c•((1:ℝ)•actualViterboGaugeGradient r x)
    simpa only [one_smul] using actual_viterbo_gauge_gradient_smul r hp hr c hc x
  obtain ⟨k,hk,hn⟩ := actual_viterbo_exists_large_nonresonant_shift T hT (max L L₀)
  have hK : L<k := (le_max_left _ _).trans_lt hk
  have hK₀ : L₀<k := (le_max_right _ _).trans_lt hk
  let X := ActualViterboLpForcing E₄ T
  let K := actualViterboLpEndomorphism J (k:ℝ) T hT.le
  let Q := actualViterboNativeLpGradient T (actualViterboShiftedGrad k q)
    (actual_viterbo_shifted_grad_lipschitz k q hLipq)
  let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT.le (actualViterboFenchelDual k H)
  have hD : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x :=
    actual_viterbo_flat_gauge_hamiltonian_hasFDerivAt r hp hr 1
  by_cases hNo : ∀u : X,Q (K u)=u→u=0
  · have hPS : ActualViterboFrechetPS Ψ := by
      intro u hu
      obtain ⟨z,σ,hσ,hlim,hc,_⟩ := actual_viterbo_fenchel_nonlinear_tail_palais_smale J
        actual_viterbo_standard_J_square actual_viterbo_standard_J_norm hK T hT.le hn H
        p q hD hL hLipq hHom B hResidual hNo u hu
      exact ⟨z,σ,hσ,hlim,hc⟩
    obtain ⟨v,hv⟩ := exists_ne (0:E₄)
    obtain ⟨u,hu,hVal⟩ := actual_viterbo_locally_flat_native_dual_positive_critical J
      actual_viterbo_standard_J_square actual_viterbo_standard_J_norm hK
      T hT hn H p hD hL s 2 hTbig hWide h0 hb hFlat v hv hPS
    have hNon := actual_viterbo_positive_native_critical_not_constant J
      actual_viterbo_standard_J_square actual_viterbo_standard_J_norm hK T hT hn
      H p hD hL h0 u hu hVal
    have hx := actual_viterbo_constructed_fenchel_critical_to_hamiltonian J
      actual_viterbo_standard_J_square actual_viterbo_standard_J_norm hK T hT.le hn
      H p hD hL u hu
    exact actual_viterbo_nonconstant_flat_gauge_periodic_to_reeb r hr hp R hR' 1
      zero_lt_one T hT _ hx hNon
  · push Not at hNo
    obtain ⟨u,hu,hnu⟩ := hNo
    exact actual_viterbo_nonzero_tail_fixedpoint_yields_reeb r hr hp R hR' 1 zero_lt_one
      T hT hK₀ hn hLipq u hnu hu

#print axioms actual_viterbo_positive_conformal_standard_S3_closed_reeb_orbit
end CannasHarness.Smooth.Ch11ViterboActualPositiveStandardS3ClosedOrbit

