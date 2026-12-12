import CannasHarness.Chapter11ViterboActualSmoothPeriodicInverse

/-! Uniqueness and exact spectral condition for the actual smooth
periodic inverse in Viterbo §2. This is not the L²/W^{1,2} theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 50000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Filter Function Topology MeasureTheory
open scoped ContDiff

namespace CannasHarness.Smooth.Ch11ViterboActualSmoothPeriodicUnique
open Ch11ViterboSmoothLinearRotation Ch11ViterboActualSmoothPeriodicInverse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem actual_viterbo_rotation_commutes (J : E→L[ℝ]E) (a : ℝ) (x : E) :
    J (actualViterboRotation J a x)=actualViterboRotation J a (J x) := by
  rw [actual_viterbo_rotation_eval,actual_viterbo_rotation_eval,map_add,map_smul,map_smul]

theorem actual_viterbo_periodic_inverse_unique (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (k T : ℝ)
    (hn : Real.cos (k*T)≠1 ∨ Real.sin (k*T)≠0)
    (f : ℝ→E) (hf : ContDiff ℝ ∞ f)
    (y : ℝ→E) (hy : ContDiff ℝ ∞ y) (hpy : Periodic y T)
    (hEq : ∀t,-J (deriv y t)+k • y t=f t) :
    y=actualViterboPeriodicInverse J k T f := by
  let P := actualViterboPrimitive J k f
  let B (t : ℝ) := actualViterboRotation J (k*t)
  let x₀ := actualViterboMonodromyInverse J (k*T) (P T)
  have hY (t : ℝ) : HasDerivAt y (J (f t)-k•J (y t)) t := by
    have h := congrArg J (hEq t)
    rw [map_add,map_neg,map_smul,hJ,neg_neg] at h
    have he : deriv y t=J (f t)-k•J (y t) := eq_sub_of_add_eq h
    exact he ▸ (hy.differentiable (by simp) t).hasDerivAt
  have hD (t : ℝ) : HasDerivAt (fun s=>B s (y s)-P s) 0 t := by
    have d := ((actual_viterbo_rotation_derivative J hJ k t).clm_apply (hY t)).sub
      (actual_viterbo_primitive_derivative J k f hf t)
    change HasDerivAt (fun s=>B s (y s)-P s)
      (k • J (B t (y t))+B t (J (f t)-k•J (y t))-B t (J (f t))) t at d
    have hc : J (B t (y t))=B t (J (y t)) := actual_viterbo_rotation_commutes J _ _
    rw [hc,map_sub,map_smul] at d
    have hzero : k•B t (J (y t))+(B t (J (f t))-k•B t (J (y t)))-B t (J (f t))=0 := by abel
    rwa [hzero] at d
  have hC (t : ℝ) : B t (y t)-P t=y 0 := by
    have h := is_const_of_deriv_eq_zero (fun t=>(hD t).differentiableAt)
      (fun t=>(hD t).deriv) t 0
    change B t (y t)-P t=B 0 (y 0)-P 0 at h
    have hB₀ : B 0=ContinuousLinearMap.id ℝ E := by
      change actualViterboRotation J (k*0)=_
      rw [mul_zero,actual_viterbo_rotation_zero]
    rw [hB₀,show P 0=0 from actual_viterbo_primitive_zero J k f,sub_zero] at h
    exact h
  have hT : y T=y 0 := by simpa only [zero_add] using hpy 0
  have hMo : actualViterboMonodromy J (k*T) (y 0)=P T := by
    have h := hC T
    rw [hT] at h
    have he : B T (y 0)=y 0+P T := sub_eq_iff_eq_add.mp h
    change B T (y 0)-y 0=P T
    rw [he,add_comm,add_sub_cancel_right]
  have h₀ : y 0=x₀ :=
    (actual_viterbo_monodromy_left_inverse J hJ hn (y 0)).symm.trans
      (congrArg (actualViterboMonodromyInverse J (k*T)) hMo)
  funext t
  have he : B t (y t)=x₀+P t := (sub_eq_iff_eq_add.mp (hC t)).trans
    (congrArg (fun u : E=>u+P t) h₀)
  change y t=actualViterboRotation J ((-k)*t) (x₀+P t)
  rw [←he,neg_mul]
  exact (actual_viterbo_rotation_left_inverse J hJ (k*t) (y t)).symm

/-- Actual smooth nonresonant inversion with the literal periodic
condition kT∉2πℤ, and no supplied boundary-value solution. -/
theorem actual_viterbo_smooth_operator_unique_onto (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (k T : ℝ)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T)
    (f : ℝ→E) (hf : ContDiff ℝ ∞ f) (hp : Periodic f T) :
    ∃! x : ℝ→E,ContDiff ℝ ∞ x ∧ Periodic x T ∧
      ∀t,-J (deriv x t)+k•x t=f t := by
  have hn' : Real.cos (k*T)≠1 ∨ Real.sin (k*T)≠0 := by
    left
    intro h
    obtain ⟨n,hn0⟩ := (Real.cos_eq_one_iff _).mp h
    exact hn n hn0
  refine ⟨actualViterboPeriodicInverse J k T f,
    actual_viterbo_smooth_periodic_inverse_correct J hJ k T hn' f hf hp,?_⟩
  rintro y ⟨hy,hpy,hEq⟩
  exact actual_viterbo_periodic_inverse_unique J hJ k T hn' f hf y hy hpy hEq

omit [CompleteSpace E] in
theorem actual_viterbo_resonant_smooth_kernel (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (k T : ℝ)
    (hn : ∃m : ℤ,(m:ℝ)*(2*Real.pi)=k*T) (u : E) :
    ∃ x : ℝ→E,ContDiff ℝ ∞ x ∧ Periodic x T ∧ x 0=u ∧
      ∀ t,-J (deriv x t)+k•x t=0 := by
  let x : ℝ→E := fun t=>actualViterboRotation J ((-k)*t) u
  have hc : Real.cos (k*T)=1 := (Real.cos_eq_one_iff _).mpr hn
  have hs : Real.sin (k*T)=0 := by
    have h := Real.sin_sq_add_cos_sq (k*T)
    rw [hc,one_pow] at h
    nlinarith
  have hB : actualViterboRotation J (-(k*T))=(ContinuousLinearMap.id ℝ E) := by
    unfold actualViterboRotation
    rw [Real.cos_neg,Real.sin_neg,hc,hs,neg_zero,zero_smul,one_smul,add_zero]
  have hS : ContDiff ℝ ∞ x :=
    (actual_viterbo_rotation_smooth J (-k)).clm_apply contDiff_const
  have h0 : x 0=u := by simp [x]
  refine ⟨x,hS,?_,h0,?_⟩
  · intro t
    change actualViterboRotation J ((-k)*(t+T)) u=actualViterboRotation J ((-k)*t) u
    have h := actual_viterbo_rotation_add J hJ ((-k)*t) (-(k*T))
    rw [hB,ContinuousLinearMap.comp_id,show (-k)*t+(-(k*T))=(-k)*(t+T) by ring] at h
    exact (congrArg (fun A : E→L[ℝ]E=>A u) h).symm
  · intro t
    have h := (actual_viterbo_rotation_derivative J hJ (-k) t).clm_apply (hasDerivAt_const t u)
    have ht : HasDerivAt x ((-k)•J (x t)) t := by
      change HasDerivAt x ((-k) • J (x t)+actualViterboRotation J ((-k)*t) 0) t at h
      rwa [map_zero,add_zero] at h
    rw [ht.deriv,map_smul,hJ]
    module

#print axioms actual_viterbo_periodic_inverse_unique
#print axioms actual_viterbo_smooth_operator_unique_onto
#print axioms actual_viterbo_resonant_smooth_kernel
end CannasHarness.Smooth.Ch11ViterboActualSmoothPeriodicUnique

