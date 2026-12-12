import CannasHarness.Chapter11ViterboActualNonlinearTailPalaisSmale
import CannasHarness.Chapter11ViterboActualGaugeTailOrbit

/-! For the actual positive conformal standard S³, either a nonzero
homogeneous-tail fixed point already gives a genuine Reeb orbit,
or the actual flat-profile dual action satisfies native Palais–Smale.
Producing a nonconstant critical point in the compactness branch is
a separate topological minimax problem. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 420000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal ContDiff Manifold RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualHomogeneousTailAlternative
open Ch11ActualStandardS3Radial Ch11ActualPositiveSphereRadialGraph Ch11ActualRadialLiouville
  Ch11ViterboActualR4ComplexStructure Ch11ViterboActualGaugeTailOrbit
  Ch11ViterboActualSphereGauge Ch11ViterboActualHomogeneousGaugeGradient
  Ch11ViterboActualGaugeGradientLipschitz Ch11ViterboActualFlatGaugeHamiltonian
  Ch11ViterboActualFlatProfileReeb Ch11ViterboActualNonlinearTailPalaisSmale
  Ch11ViterboActualLpIntegralPotential Ch11ViterboActualLpDualQuadratic
  Ch11ViterboActualNativeDualAction Ch11ViterboActualShiftedLpAsymptotic
  Ch11ViterboActualShiftedGradientInverse Ch11ViterboActualFenchelConjugate
  Ch11ViterboActualFenchelHamiltonianCorrespondence Ch11ViterboActualNonresonantHamiltonianCutoff
  Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpEndomorphism
  Ch11ViterboActualSmoothPeriodicInverse Ch11ViterboActualContinuousHamiltonianCurve
  Ch10GrayNativeContactCoordinates Ch27NativePullback
local notation "IS" => 𝓘(ℝ,E₃)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "J" => actualViterboStandardJ

theorem actual_viterbo_nonzero_tail_fixedpoint_yields_reeb
    (r : NativeWeinsteinS3→ℝ) (hr : ContMDiff IS IR ∞ r) (hrpos : ∀q,0<r q)
    (R : SmoothVectorField E₃ NativeWeinsteinS3)
    (hR : IsReebVectorField (Form.pullback (E:=E₃) (actualWeinsteinSphereRadialGraph r)
      (actualWeinsteinLiouville actualWeinsteinOmegaR4)) R)
    (a : ℝ) (ha : 0<a) (T : ℝ) (hT : 0<T)
    {L k : ℝ≥0} (hK : L<k) (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (hL : LipschitzWith L (fun v : E₄=>a•actualViterboGaugeGradient r v))
    (u : ActualViterboLpForcing E₄ T) (hu : u≠0)
    (hFixed : actualViterboNativeLpGradient T
        (actualViterboShiftedGrad k (fun v : E₄=>a•actualViterboGaugeGradient r v))
        (actual_viterbo_shifted_grad_lipschitz k _ hL)
        (actualViterboLpEndomorphism J (k:ℝ) T hT.le u)=u) :
    ∃ (P : ℝ) (γ : ℝ→NativeWeinsteinS3),0<P ∧ ContMDiff IR IS ∞ γ ∧ Periodic γ P ∧
      ∀t,mfderiv IR IS γ t (1:ℝ)=R.atPoint (γ t) := by
  let g := actualViterboSphereGauge r
  let H : E₄→ℝ := fun v=>a*g v
  let q : E₄→E₄ := fun v=>a•actualViterboGaugeGradient r v
  let K := actualViterboLpEndomorphism J (k:ℝ) T hT.le
  let Q := actualViterboNativeLpGradient T (actualViterboShiftedGrad k q)
    (actual_viterbo_shifted_grad_lipschitz k q hL)
  let N := actualViterboNativeLpGradient T (actualViterboShiftInverse hK q hL)
    (actual_viterbo_shift_inverse_lipschitz hK q hL)
  let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT.le (actualViterboFenchelDual k H)
  let x := actualViterboPeriodicInverse J (k:ℝ) T u
  have hD (v : E₄) : HasFDerivAt H (innerSL ℝ (q v)) v := by
    change HasFDerivAt (a•g) (innerSL ℝ (a•actualViterboGaugeGradient r v)) v
    have he : innerSL ℝ (a•actualViterboGaugeGradient r v)=a•innerSL ℝ (actualViterboGaugeGradient r v) := by
      apply ContinuousLinearMap.ext
      intro w
      exact real_inner_smul_left (actualViterboGaugeGradient r v) w a
    rw [he]
    exact (actual_viterbo_gauge_hasFDerivAt_gradient r hrpos hr v).const_smul a
  change Q (K u)=u at hFixed
  have hN : N u=K u := by
    have hh : N (Q (K u))=K u := (actual_viterbo_native_shift_gradients_left_inverse hK T q hL).2 (K u)
    rwa [hFixed] at hh
  have hC : fderiv ℝ Ψ u=0 := by
    have hh := (actual_viterbo_constructed_fenchel_dual_hasFDerivAt J
      actual_viterbo_standard_J_square actual_viterbo_standard_J_norm hK T hT.le hn
      H q hD hL u).fderiv
    change fderiv ℝ Ψ u=actualViterboLpPairingCLM T (N u-K u) at hh
    rw [hh,hN,sub_self,map_zero]
  have hx : ActualViterboHamiltonianCurve (fun v=>J (q v)) T x :=
    actual_viterbo_constructed_fenchel_critical_to_hamiltonian J
      actual_viterbo_standard_J_square actual_viterbo_standard_J_norm hK T hT.le hn
      H q hD hL u hC
  have hxSome : ∃ t∈Icc (0:ℝ) T,x t≠0 := by
    by_contra! hx0
    let μ := actualViterboPeriodMeasure T
    have heK : (K u : ℝ→E₄)=ᵐ[μ] x := actual_viterbo_Lp_endomorphism_formula_ae J (k:ℝ) T hT.le u
    have heQ : (Q (K u) : ℝ→E₄)=ᵐ[μ] fun t=>actualViterboShiftedGrad k q ((K u) t) :=
      actual_viterbo_native_Lp_gradient_ae T _ _ (K u)
    have hZero : ((0 : ActualViterboLpForcing E₄ T) : ℝ→E₄)=ᵐ[μ] 0 := Lp.coeFn_zero E₄ 2 μ
    have hz : q 0=0 := by
      change a•actualViterboGaugeGradient r 0=0
      rw [actual_viterbo_gauge_gradient_zero r hrpos hr,smul_zero]
    have huu : u=0 := by
      apply Lp.ext
      filter_upwards [heK,heQ,hZero,
        (ae_restrict_mem measurableSet_Ioc : ∀ᵐ t ∂μ,t∈Ioc (0:ℝ) T)] with t h1 h2 h3 ht
      have huT : u t=(Q (K u)) t := congrArg (fun v : ActualViterboLpForcing E₄ T=>v t) hFixed.symm
      rw [huT,h2,h1,hx0 t (Ioc_subset_Icc_self ht),h3]
      change q 0+(k:ℝ)•(0:E₄)=0
      rw [hz,smul_zero,add_zero]
    exact hu huu
  obtain ⟨y,hy,hNon⟩ := actual_viterbo_gauge_tail_orbit_yields_nonconstant_profile
    r hr hrpos a ha T hT x hx hxSome
  exact actual_viterbo_nonconstant_flat_gauge_periodic_to_reeb r hr hrpos R hR a ha T hT y hy hNon

theorem actual_viterbo_positive_S3_flat_gauge_compactness_alternative
    (f : NativeWeinsteinS3→ℝ) (hf : ContMDiff IS IR ∞ f) (hfpos : ∀q,0<f q)
    (R : SmoothVectorField E₃ NativeWeinsteinS3)
    (hR : IsReebVectorField (fun q=>f q•actualWeinsteinStandardAlphaS3 q) R)
    (a : ℝ) (ha : 0<a) (T : ℝ) (hT : 0<T) :
    ∃ (r : NativeWeinsteinS3→ℝ) (k : ℝ≥0),
      let X := ActualViterboLpForcing E₄ T
      let H := actualViterboFlatGaugeHamiltonian r a
      let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT.le (actualViterboFenchelDual k H)
      let ReebOrbit : Prop := ∃ (P : ℝ) (γ : ℝ→NativeWeinsteinS3),
        0<P ∧ ContMDiff IR IS ∞ γ ∧ Periodic γ P ∧ ∀t,mfderiv IR IS γ t (1:ℝ)=R.atPoint (γ t)
      (∀q,r q^2=f q) ∧
      (ReebOrbit ∨
        ((∀ u : ℕ→X,Tendsto (fun n=>fderiv ℝ Ψ (u n)) atTop (𝓝 0) →
          ∃ x : X,∃ σ : ℕ→ℕ,StrictMono σ ∧ Tendsto (u∘σ) atTop (𝓝 x) ∧ fderiv ℝ Ψ x=0) ∧
        (∀ u : X,fderiv ℝ Ψ u=0 →
          (∃t∈Icc (0:ℝ) T,actualViterboPeriodicInverse J (k:ℝ) T u t≠
            actualViterboPeriodicInverse J (k:ℝ) T u 0) → ReebOrbit))) := by
  obtain ⟨r,hr,hp',hSq,_,_,_,hAlpha,_⟩ := actual_weinstein_S3_conformal_contact_type f hf hfpos
  have hR' : IsReebVectorField (Form.pullback (E:=E₃) (actualWeinsteinSphereRadialGraph r)
      (actualWeinsteinLiouville actualWeinsteinOmegaR4)) R := by rwa [hAlpha]
  let p := actualViterboFlatGaugeGradient r a
  let q : E₄→E₄ := fun v=>a•actualViterboGaugeGradient r v
  let H := actualViterboFlatGaugeHamiltonian r a
  obtain ⟨_,⟨L,hL⟩,⟨B,hB⟩,_⟩ := actual_viterbo_flat_gauge_gradient_good r hp' hr a
  obtain ⟨L₀,hL₀⟩ := actual_viterbo_gauge_gradient_global_lipschitz r hp' hr
  let L' : ℝ≥0 := ‖a‖₊*L₀
  have hL' : LipschitzWith L' q := LipschitzWith.of_dist_le_mul fun v w=>by
    have hh := hL₀.dist_le_mul v w
    simp only [dist_eq_norm] at hh ⊢
    change ‖a•actualViterboGaugeGradient r v-a•actualViterboGaugeGradient r w‖≤(‖a‖*(L₀:ℝ))*‖v-w‖
    rw [←smul_sub,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (norm_nonneg a)
  have hHom (b : ℝ) (hb : 0<b) (v : E₄) : q (b•v)=b•q v := by
    change a•actualViterboGaugeGradient r (b•v)=b•(a•actualViterboGaugeGradient r v)
    rw [actual_viterbo_gauge_gradient_smul r hp' hr b hb v,smul_comm a b]
  obtain ⟨k,hk,hn⟩ := actual_viterbo_exists_large_nonresonant_shift T hT (max L L')
  have hK : L<k := (le_max_left _ _).trans_lt hk
  have hK' : L'<k := (le_max_right _ _).trans_lt hk
  let X := ActualViterboLpForcing E₄ T
  let K := actualViterboLpEndomorphism J (k:ℝ) T hT.le
  let Q := actualViterboNativeLpGradient T (actualViterboShiftedGrad k q)
    (actual_viterbo_shifted_grad_lipschitz k q hL')
  let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT.le (actualViterboFenchelDual k H)
  have hD : ∀v,HasFDerivAt H (innerSL ℝ (p v)) v :=
    actual_viterbo_flat_gauge_hamiltonian_hasFDerivAt r hp' hr a
  refine ⟨r,k,hSq,?_⟩
  by_cases hNo : ∀u : X,Q (K u)=u→u=0
  · right
    refine ⟨?_,?_⟩
    · intro u hu
      obtain ⟨z,σ,hσ,hlim,hc,_⟩ := actual_viterbo_fenchel_nonlinear_tail_palais_smale J
        actual_viterbo_standard_J_square actual_viterbo_standard_J_norm hK T hT.le hn H
        p q hD hL hL' hHom B hB hNo u hu
      exact ⟨z,σ,hσ,hlim,hc⟩
    · intro u hu hNon
      have hx := actual_viterbo_constructed_fenchel_critical_to_hamiltonian J
        actual_viterbo_standard_J_square actual_viterbo_standard_J_norm hK T hT.le hn H
        p hD hL u hu
      exact actual_viterbo_nonconstant_flat_gauge_periodic_to_reeb r hr hp' R hR'
        a ha T hT _ hx hNon
  · left
    push Not at hNo
    obtain ⟨u,hFixed,hU⟩ := hNo
    exact actual_viterbo_nonzero_tail_fixedpoint_yields_reeb r hr hp' R hR' a ha T hT
      hK' hn hL' u hU hFixed

#print axioms actual_viterbo_nonzero_tail_fixedpoint_yields_reeb
#print axioms actual_viterbo_positive_S3_flat_gauge_compactness_alternative
end CannasHarness.Smooth.Ch11ViterboActualHomogeneousTailAlternative
