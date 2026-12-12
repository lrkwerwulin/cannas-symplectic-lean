import CannasHarness.Chapter11ViterboActualShellPlateau
import CannasHarness.Chapter11ViterboActualPositiveEnergyBand
import CannasHarness.Chapter11ViterboActualQuadraticOffsetAnalytic
import CannasHarness.Chapter11ViterboActualLinkedPositiveCritical
import CannasHarness.Chapter11ViterboActualNativePalaisSmale
import CannasHarness.Chapter11ViterboActualNonresonantHamiltonianCutoff
import CannasHarness.Chapter11ViterboActualConstantCriticalValue
import CannasHarness.Chapter11ViterboActualSmoothPeriodicLift

/-! Genuine periodic Hamiltonian trajectory in the open transition
of a bounded collar-height function. Both central and quadratic
exterior completions are excluded by exact critical-action signs.
This is the analytic collar route; constructing a literal Liouville
collar and its normalized Reeb transfer are separate geometric work. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12500000
set_option synthInstance.maxHeartbeats 650000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace NNReal ENNReal

namespace CannasHarness.Smooth.Ch11ViterboActualBoundedCollarPeriodic
open Ch11ViterboActualShellPlateau Ch11ViterboActualExteriorRadialCap
open Ch11ViterboActualPositiveEnergyBand Ch11ViterboActualCriticalActionDensity
open Ch11ViterboActualQuadraticOffsetAnalytic Ch11ViterboActualQuadraticTailGradient
open Ch11ViterboActualLinkedPositiveCritical Ch11ViterboActualNativePalaisSmale
open Ch11ViterboActualNonresonantHamiltonianCutoff Ch11ViterboActualReducedLipschitzPS
open Ch11ViterboActualConstantCriticalValue Ch11ViterboActualSmoothPeriodicLift
open Ch11ViterboActualSmoothPlateauProfile Ch11ViterboActualPeriodicLpRepresentative
open Ch11ViterboActualNativeDualAction Ch11ViterboActualFenchelConjugate
open Ch11ViterboActualFenchelHamiltonianCorrespondence Ch11ViterboActualSmoothPeriodicInverse
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

theorem actual_viterbo_native_transition_collar_has_periodic_hamiltonian_orbit
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    (g : E→ℝ) (hG : ContDiff ℝ ∞ g) (h01 : ∀x,g x∈Icc (0:ℝ) 1)
    (B : ℝ) (hB : 0<B) (hOut : ∀x,B<‖x‖^2→g x=1)
    (r : ℝ) (hr : 0<r) (hFlat : ∀x,‖x‖≤r→g x=0) :
    ∃ P : ℝ, ∃ γ : ℝ→E, 0<P ∧ ContDiff ℝ ∞ γ ∧ Periodic γ P ∧
      (∀t,g (γ t)∈Ioo (0:ℝ) 1) ∧
      (∀t,HasDerivAt γ (J (actualViterboCompactGradient g (γ t))) t) ∧
      ∃ t,γ t≠γ 0 := by
  let q := actualViterboCompactGradient g
  have hq (x : E) : HasFDerivAt g (innerSL ℝ (q x)) x :=
    actual_viterbo_compact_gradient_hasFDerivAt g hG x
  have hqSmooth : ContDiff ℝ ∞ q := by
    change ContDiff ℝ ∞ ((InnerProductSpace.toDual ℝ E).symm∘(fderiv ℝ g))
    exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
      (hG.fderiv_right (by rw [ENat.coe_top_add_one]))
  let ell : ℝ≥0 := ⟨actualViterboOddSlope 1 1,(actual_viterbo_odd_slope_pos 1 zero_lt_one 1).le⟩
  have hEll : 0<(ell:ℝ) := actual_viterbo_odd_slope_pos 1 zero_lt_one 1
  let a := (ell:ℝ)/2
  have ha : 0<a := half_pos hEll
  have hEllA : (ell:ℝ)=2*a := by dsimp only [a]; ring
  have hSpeed : (2*Real.pi)/(1:ℝ)<2*a := by
    rw [div_one,←hEllA]
    change 2*Real.pi<(2*((1:ℕ):ℝ)+1)*Real.pi/1
    norm_num
    linarith only [Real.pi_pos]
  let C := a*(B+1)+1
  have hC : 0<C := add_pos (mul_pos ha (by linarith only [hB])) zero_lt_one
  have hC' : a*(B+1)≤C := le_add_of_nonneg_right zero_le_one
  let H := actualViterboShellH g B a C
  let p := actualViterboShellP q B a C
  have hH := actual_viterbo_shell_H_smooth g hG B a C
  have hp := actual_viterbo_shell_hasFDerivAt g q hq B a C
  have h0 : ∀x,0≤H x := actual_viterbo_shell_nonnegative g (fun x=>(h01 x).1) B a C ha hC.le
  have hBad : ∀x,H x≤0 ∨ C≤H x→actualViterboCriticalActionDensity H p x≤0 :=
    actual_viterbo_shell_off_band_action_nonpositive g q hq h01 B a C ha hC hC' hOut
  let D := C+actualViterboFlatRadialProfile a 2-a*(B+1)
  let R := Real.sqrt (B+1)
  have hTail (x : E) (hx : R≤‖x‖) : H x=((ell:ℝ)/2)*‖x‖^2+D := by
    have h2 : B+1≤‖x‖^2 := calc
      _ = R^2 := (Real.sq_sqrt (by linarith only [hB])).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx _
    have hg1 := hOut x ((lt_add_of_pos_right B zero_lt_one).trans_le h2)
    have hExt := (actual_viterbo_exterior_radial_exact_quadratic_tail B a 0 x h2).1
    change C*g x+actualViterboExteriorRadialH B a 0 x=a*‖x‖^2+D
    rw [hg1,mul_one,hExt]
    dsimp only [D]
    ring
  obtain ⟨L,Q,A,hL,hQ,hLow⟩ := actual_viterbo_actual_constant_offset_quadratic_analytic
    H p hH hp ell R D hTail
  obtain ⟨k,hK,hn⟩ := actual_viterbo_exists_large_nonresonant_shift 1 zero_lt_one L
  let Ψ := actualViterboNativeDualAction J (k:ℝ) 1 zero_le_one (actualViterboFenchelDual k H)
  have hPS : ActualViterboFrechetPS Ψ := by
    intro u hu
    have hRes : (k:ℝ)+(ell:ℝ)≠0 := (add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) hEll).ne'
    obtain ⟨z,σ,hσ,hlim,hDer,_,_⟩ := actual_viterbo_fenchel_native_palais_smale J hJ hJi hK
      1 zero_le_one hn H p hp hL (ell:ℝ) Q hRes
      (actual_viterbo_odd_slope_nonresonant 1 zero_lt_one 1) hQ u hu
    exact ⟨z,σ,hσ,hlim,hDer⟩
  let b := min r (Real.sqrt B)
  have hb : 0<b := lt_min hr (Real.sqrt_pos.mpr hB)
  have hBFlat (x : E) (hx : ‖x‖≤b) : H x=0 ∧ p x=0 := by
    have hgZ := hFlat x (hx.trans (min_le_left _ _))
    have hqZ := actual_viterbo_gradient_zero_at_formal_global_min g q x (hq x)
      (fun y=>by rw [hgZ]; exact (h01 y).1)
    have hN : ‖x‖^2≤B := calc
      _≤(Real.sqrt B)^2 := pow_le_pow_left₀ (norm_nonneg _) (hx.trans (min_le_right _ _)) _
      _=_ := Real.sq_sqrt hB.le
    obtain ⟨he,hpe⟩ := actual_viterbo_exterior_radial_plateau B a 0 x hN
    change C*g x+actualViterboExteriorRadialH B a 0 x=0 ∧ C•q x+actualViterboExteriorRadialP B a x=0
    rw [hgZ,hqZ,he,hpe,mul_zero,smul_zero]
    exact ⟨zero_add _,zero_add _⟩
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  obtain ⟨u,hu,hVal⟩ := actual_viterbo_locally_flat_native_dual_positive_critical J hJ hJi hK
    1 zero_lt_one hn H p hp hL a A hSpeed hLow h0 hb hBFlat v hv hPS
  let x := actualViterboPeriodicInverse J (k:ℝ) 1 u
  have hx := actual_viterbo_constructed_fenchel_critical_to_hamiltonian J hJ hJi hK
    1 zero_le_one hn H p hp hL u hu
  obtain ⟨hEn,_⟩ := actual_viterbo_positive_native_critical_selects_open_energy_band J hJ hJi hK
    1 zero_lt_one hn H p hp hL 0 C hBad u hu hVal
  have hPsm : ContDiff ℝ ∞ p := by
    change ContDiff ℝ ∞ (fun x=>C•q x+(2*a*actualViterboRamp (‖x‖^2-B+1))•x)
    exact (contDiff_const.smul hqSmooth).add
      ((contDiff_const.mul (actual_viterbo_ramp_contDiff.comp
        (((contDiff_norm_sq ℝ).sub contDiff_const).add contDiff_const))).smul contDiff_id)
  obtain ⟨Γ,hΓx,hΓPer,hΓ,hΓD⟩ := actual_viterbo_smooth_real_periodic_extension
    (fun x=>J (p x)) (J.contDiff.comp hPsm) 1 zero_lt_one x hx
  have hΓ0 : Γ 0=x 0 := hΓx (by simp)
  have hE0 (t : ℝ) : HasDerivAt (H∘Γ) 0 t := by
    have hd : HasDerivAt (H∘Γ) (inner ℝ (p (Γ t)) (J (p (Γ t)))) t :=
      HasFDerivAt.comp_hasDerivAt_of_eq t (hp (Γ t)) (hΓD t) rfl
    rwa [viterbo_inner_with_orthogonal_complex_structure_self_zero J hJ hJi] at hd
  have hΓEn (t : ℝ) : H (Γ t)∈Ioo 0 C := by
    have he := is_const_of_deriv_eq_zero (fun s=>(hE0 s).differentiableAt)
      (fun s=>(hE0 s).deriv) t 0
    change H (Γ t)=H (Γ 0) at he
    rw [he,hΓ0]
    exact hEn
  let γ : ℝ→E := fun t=>Γ (t/C)
  have hγ : ContDiff ℝ ∞ γ :=
    hΓ.comp (contDiff_id.div_const C)
  have hγ0 : γ 0=Γ 0 := by simp [γ]
  have hγPer : Periodic γ C := by
    intro t
    change Γ ((t+C)/C)=Γ (t/C)
    rw [add_div,div_self hC.ne']
    exact hΓPer (t/C)
  have hγD (t : ℝ) : HasDerivAt γ (J (q (γ t))) t := by
    have hTime : HasDerivAt (fun s : ℝ=>s/C) (1/C) t := (hasDerivAt_id t).div_const C
    have hd := (hΓD (t/C)).scomp t hTime
    have hz := actual_viterbo_shell_open_band_literal_collar g B a C hC ha hOut (hΓEn (t/C))
    have hp0 : p (γ t)=C•q (γ t) := by
      change C•q (γ t)+actualViterboExteriorRadialP B a (γ t)=C•q (γ t)
      rw [(actual_viterbo_exterior_radial_plateau B a 0 (γ t) hz.2.1).2,add_zero]
    change HasDerivAt γ ((1/C)•J (p (γ t))) t at hd
    rwa [hp0,map_smul,smul_smul,one_div,inv_mul_cancel₀ hC.ne',one_smul] at hd
  refine ⟨C,γ,hC,hγ,hγPer,?_,hγD,?_⟩
  · intro t
    exact (actual_viterbo_shell_open_band_literal_collar g B a C hC ha hOut (hΓEn (t/C))).1
  · obtain ⟨t,ht,hne⟩ := actual_viterbo_positive_native_critical_not_constant J hJ hJi hK
      1 zero_lt_one hn H p hp hL h0 u hu hVal
    refine ⟨C*t,?_⟩
    have hRes : (C*t)/C=t := by field_simp [hC.ne']
    change Γ ((C*t)/C)≠γ 0
    rwa [hRes,hγ0,hΓ0,hΓx ht]

#print axioms actual_viterbo_native_transition_collar_has_periodic_hamiltonian_orbit
end CannasHarness.Smooth.Ch11ViterboActualBoundedCollarPeriodic

