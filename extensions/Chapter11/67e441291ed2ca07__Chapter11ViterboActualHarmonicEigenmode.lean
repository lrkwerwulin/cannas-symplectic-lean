import CannasHarness.Chapter11ViterboActualNativeSpectralSignBounds
import CannasHarness.Chapter11ViterboActualSmoothPeriodicUnique

/-! Actual rotation traces give nonzero eigenvectors of the
native periodic L² resolvent, with the exact integer frequency
and eigenvalue. No abstract Fourier basis is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 380000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualHarmonicEigenmode
open Ch11ViterboSmoothLinearRotation Ch11ViterboActualSmoothPeriodicInverse
  Ch11ViterboActualSmoothPeriodicUnique Ch11ViterboActualPeriodicLpRepresentative
  Ch11ViterboActualLpEndomorphism
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem actual_viterbo_harmonic_trace_native_eigenmode
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v)
    (k T : ℝ) (hT : 0<T) (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T)
    (m : ℤ) (v : E) (hv : v≠0) :
    let wFreq := (m:ℝ)*(2*Real.pi)/T
    ∃ u : ActualViterboLpForcing E T,u≠0 ∧
      (u : ℝ→E)=ᵐ[actualViterboPeriodMeasure T] (fun t=>actualViterboRotation J (wFreq*t) v) ∧
      actualViterboLpEndomorphism J k T hT.le u=(k+wFreq)⁻¹•u := by
  let wFreq := (m:ℝ)*(2*Real.pi)/T
  have hwFreq : wFreq*T=(m:ℝ)*(2*Real.pi) := div_mul_cancel₀ _ hT.ne'
  have hkwFreq : k+wFreq≠0 := by
    intro h
    have he : k*T+wFreq*T=0 := by
      rw [←add_mul,h,zero_mul]
    apply hn (-m)
    push_cast
    linarith only [he,hwFreq]
  let f : ℝ→E := fun t=>actualViterboRotation J (wFreq*t) v
  have hF : ContDiff ℝ ∞ f := (actual_viterbo_rotation_smooth J wFreq).clm_apply contDiff_const
  have hC : Real.cos (wFreq*T)=1 := (Real.cos_eq_one_iff _).mpr ⟨m,hwFreq.symm⟩
  have hS : Real.sin (wFreq*T)=0 := by
    have h := Real.sin_sq_add_cos_sq (wFreq*T)
    rw [hC,one_pow] at h
    nlinarith
  have hID : actualViterboRotation J (wFreq*T)=ContinuousLinearMap.id ℝ E := by
    unfold actualViterboRotation
    rw [hC,hS,one_smul,zero_smul,add_zero]
  have hFP : Periodic f T := by
    intro t
    have hh := actual_viterbo_rotation_add J hJ (wFreq*t) (wFreq*T)
    rw [hID,ContinuousLinearMap.comp_id,←mul_add] at hh
    exact (congrArg (fun A : E→L[ℝ]E=>A v) hh).symm
  have hFN (t : ℝ) : f t≠0 := by
    intro h
    have hh := actual_viterbo_rotation_left_inverse J hJ (wFreq*t) v
    change actualViterboRotation J (-(wFreq*t)) (f t)=v at hh
    rw [h,map_zero] at hh
    exact hv hh.symm
  let c : C(↥(Icc (0:ℝ) T),E) := ⟨fun t=>f t.val,hF.continuous.comp continuous_subtype_val⟩
  let u := actualViterboTraceToLp T hT.le c
  let μ := actualViterboPeriodMeasure T
  have huAe : (u : ℝ→E)=ᵐ[μ] f := by
    refine (actual_viterbo_trace_toLp_ae T hT.le c).trans ?_
    filter_upwards [(ae_restrict_mem measurableSet_Ioc : ∀ᵐ t ∂μ,t∈Ioc (0:ℝ) T)] with t ht
    change f (projIcc (0:ℝ) T hT.le t)=f t
    rw [projIcc_of_mem hT.le (Ioc_subset_Icc_self ht)]
  have huN : u≠0 := by
    intro h0
    have hu0 := huAe
    rw [h0] at hu0
    have hBad : ∀ᵐ t ∂μ,False := by
      filter_upwards [hu0,Lp.coeFn_zero E 2 μ] with t ht hZ
      exact hFN t (ht.symm.trans hZ)
    have hμ : μ univ=0 := by
      simpa only [not_false_eq_true,Set.setOf_true] using (ae_iff.mp hBad)
    have hn0 : μ univ≠0 := by
      simpa [μ,actualViterboPeriodMeasure,Real.volume_Ioc] using hT
    exact hn0 hμ
  let d := (k+wFreq)⁻¹
  let y : ℝ→E := fun t=>d•f t
  have hy : ContDiff ℝ ∞ y := (contDiff_const (c:=d)).smul hF
  have hyP : Periodic y T := fun t=>congrArg (fun x : E=>d•x) (hFP t)
  have hD (t : ℝ) : HasDerivAt f (wFreq•J (f t)) t := by
    have h := (actual_viterbo_rotation_derivative J hJ wFreq t).clm_apply (hasDerivAt_const t v)
    change HasDerivAt f (wFreq•J (f t)+actualViterboRotation J (wFreq*t) 0) t at h
    rwa [map_zero,add_zero] at h
  have hyOp (t : ℝ) : -J (deriv y t)+k•y t=f t := by
    have h := ((hD t).const_smul d).deriv
    change deriv y t=d•(wFreq•J (f t)) at h
    rw [h,map_smul,map_smul,hJ]
    have he : d*wFreq+k*d=1 := by
      change (k+wFreq)⁻¹*wFreq+k*(k+wFreq)⁻¹=1
      field_simp [hkwFreq]
      ring
    change -(d•(wFreq•(-f t)))+k•(d•f t)=f t
    calc
      _=(d*wFreq+k*d)•f t := by module
      _=_ := by rw [he,one_smul]
  have hyInv : y=actualViterboPeriodicInverse J k T f :=
    actual_viterbo_periodic_inverse_unique J hJ k T
      (Or.inl (fun h=>(Real.cos_eq_one_iff _).mp h |>.elim (fun z hz=>hn z hz))) f hF y hy hyP hyOp
  refine ⟨u,huN,huAe,?_⟩
  apply Lp.ext
  filter_upwards [actual_viterbo_Lp_endomorphism_formula_ae J k T hT.le u,
    Lp.coeFn_smul d u,huAe,(ae_restrict_mem measurableSet_Ioc : ∀ᵐ t ∂μ,t∈Ioc (0:ℝ) T)]
    with t h1 h2 h3 ht
  have hA := actual_viterbo_period_formula_ae_independent J k T hT.le huAe (Ioc_subset_Icc_self ht)
  change (actualViterboLpEndomorphism J k T hT.le u) t=(d•u) t
  rw [h1,hA,←hyInv,h2,Pi.smul_apply,h3]

#print axioms actual_viterbo_harmonic_trace_native_eigenmode
end CannasHarness.Smooth.Ch11ViterboActualHarmonicEigenmode
