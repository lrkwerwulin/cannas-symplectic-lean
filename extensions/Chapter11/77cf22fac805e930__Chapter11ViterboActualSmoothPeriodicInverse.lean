import CannasHarness.Chapter11ViterboSmoothLinearRotation

/-! Genuine existence and uniqueness of the nonresonant, smooth
periodic inverse of -J∂t+kI. The variation-of-constants path and
both periodicity and uniqueness are proved directly. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 51000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Filter Function Topology MeasureTheory
open scoped ContDiff

namespace CannasHarness.Smooth.Ch11ViterboActualSmoothPeriodicInverse
open Ch11ViterboSmoothLinearRotation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def actualViterboIntegrand (J : E→L[ℝ]E) (k : ℝ) (f : ℝ→E) (t : ℝ) : E :=
  actualViterboRotation J (k*t) (J (f t))

def actualViterboPrimitive (J : E→L[ℝ]E) (k : ℝ) (f : ℝ→E) (t : ℝ) : E :=
  ∫ s in (0:ℝ)..t,actualViterboIntegrand J k f s

def actualViterboPeriodicInverse (J : E→L[ℝ]E) (k T : ℝ) (f : ℝ→E) (t : ℝ) : E :=
  actualViterboRotation J ((-k)*t)
    (actualViterboMonodromyInverse J (k*T) (actualViterboPrimitive J k f T)+
      actualViterboPrimitive J k f t)

omit [CompleteSpace E] in
theorem actual_viterbo_integrand_smooth (J : E→L[ℝ]E) (k : ℝ) (f : ℝ→E)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (actualViterboIntegrand J k f) :=
  (actual_viterbo_rotation_smooth J k).clm_apply (J.contDiff.comp hf)

theorem actual_viterbo_primitive_derivative (J : E→L[ℝ]E) (k : ℝ) (f : ℝ→E)
    (hf : ContDiff ℝ ∞ f) (t : ℝ) : HasDerivAt (actualViterboPrimitive J k f)
      (actualViterboIntegrand J k f t) t := by
  have h := (actual_viterbo_integrand_smooth J k f hf).continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem actual_viterbo_primitive_smooth (J : E→L[ℝ]E) (k : ℝ) (f : ℝ→E)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (actualViterboPrimitive J k f) := by
  apply contDiff_infty_iff_deriv.mpr
  have hD := actual_viterbo_primitive_derivative J k f hf
  exact ⟨fun t=>(hD t).differentiableAt,(funext fun t=>(hD t).deriv).symm ▸
    actual_viterbo_integrand_smooth J k f hf⟩

omit [CompleteSpace E] in
@[simp] theorem actual_viterbo_primitive_zero (J : E→L[ℝ]E) (k : ℝ) (f : ℝ→E) :
    actualViterboPrimitive J k f 0=0 := by simp [actualViterboPrimitive]

omit [CompleteSpace E] in
private theorem actual_viterbo_rotation_apply_add (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (s t : ℝ) (x : E) :
    actualViterboRotation J (s+t) x=
      actualViterboRotation J s (actualViterboRotation J t x) :=
  (congrArg (fun L : E→L[ℝ]E=>L x) (actual_viterbo_rotation_add J hJ s t)).symm

theorem actual_viterbo_primitive_translation (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (k T : ℝ)
    (f : ℝ→E) (hf : ContDiff ℝ ∞ f) (hp : Periodic f T) (t : ℝ) :
    actualViterboPrimitive J k f (t+T)=
      actualViterboPrimitive J k f T+actualViterboRotation J (k*T) (actualViterboPrimitive J k f t) := by
  let P := actualViterboPrimitive J k f
  let a := actualViterboIntegrand J k f
  let B := actualViterboRotation J (k*T)
  have he (s : ℝ) : a (s+T)=B (a s) := by
    change actualViterboRotation J (k*(s+T)) (J (f (s+T)))=
      actualViterboRotation J (k*T) (actualViterboRotation J (k*s) (J (f s)))
    rw [hp s,show k*(s+T)=k*T+k*s by ring,actual_viterbo_rotation_apply_add J hJ]
  have hD (s : ℝ) : HasDerivAt (fun z=>P (z+T)-B (P z)) 0 s := by
    have d : HasDerivAt P (a (s+T)) (s+T) := actual_viterbo_primitive_derivative J k f hf _
    have d0 : HasDerivAt P (a s) s := actual_viterbo_primitive_derivative J k f hf _
    have d2 := (B.hasFDerivAt.comp s d0.hasFDerivAt).hasDerivAt
    change HasDerivAt (fun z=>B (P z)) (B ((1:ℝ)•a s)) s at d2
    rw [one_smul] at d2
    have h := (d.scomp s ((hasDerivAt_id s).add_const T)).sub d2
    change HasDerivAt (fun z=>P (z+T)-B (P z)) ((1:ℝ)•a (s+T)-B (a s)) s at h
    rwa [one_smul,he s,sub_self] at h
  have h := is_const_of_deriv_eq_zero (fun s=>(hD s).differentiableAt) (fun s=>(hD s).deriv) t 0
  change P (t+T)-B (P t)=P (0+T)-B (P 0) at h
  rw [zero_add,show P 0=0 from actual_viterbo_primitive_zero J k f,map_zero,sub_zero] at h
  exact sub_eq_iff_eq_add.mp h

theorem actual_viterbo_periodic_inverse_derivative (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (k T : ℝ) (f : ℝ→E)
    (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    HasDerivAt (actualViterboPeriodicInverse J k T f)
      (J (f t)-k • J (actualViterboPeriodicInverse J k T f t)) t := by
  let P := actualViterboPrimitive J k f
  let x₀ := actualViterboMonodromyInverse J (k*T) (P T)
  let B := actualViterboRotation J ((-k)*t)
  let x := actualViterboPeriodicInverse J k T f
  have hD := (actual_viterbo_rotation_derivative J hJ (-k) t).clm_apply
    ((actual_viterbo_primitive_derivative J k f hf t).const_add x₀)
  change HasDerivAt x ((-k) • J (x t)+B (actualViterboIntegrand J k f t)) t at hD
  have hB : B (actualViterboIntegrand J k f t)=J (f t) := by
    change actualViterboRotation J ((-k)*t) (actualViterboRotation J (k*t) (J (f t)))=J (f t)
    rw [neg_mul,actual_viterbo_rotation_left_inverse J hJ]
  rw [hB,neg_smul,neg_add_eq_sub] at hD
  exact hD

theorem actual_viterbo_periodic_inverse_smooth (J : E→L[ℝ]E) (k T : ℝ)
    (f : ℝ→E) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (actualViterboPeriodicInverse J k T f) :=
  (actual_viterbo_rotation_smooth J (-k)).clm_apply
    (contDiff_const.add (actual_viterbo_primitive_smooth J k f hf))

theorem actual_viterbo_periodic_inverse_periodic (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (k T : ℝ)
    (hn : Real.cos (k*T)≠1 ∨ Real.sin (k*T)≠0)
    (f : ℝ→E) (hf : ContDiff ℝ ∞ f) (hp : Periodic f T) :
    Periodic (actualViterboPeriodicInverse J k T f) T := by
  let P := actualViterboPrimitive J k f
  let x₀ := actualViterboMonodromyInverse J (k*T) (P T)
  let B := actualViterboRotation J (k*T)
  have he : B x₀-x₀=P T := actual_viterbo_monodromy_right_inverse J hJ hn (P T)
  have h0 : x₀+P T=B x₀ := (sub_eq_iff_eq_add'.mp he).symm
  intro t
  change actualViterboRotation J ((-k)*(t+T)) (x₀+P (t+T))=
    actualViterboRotation J ((-k)*t) (x₀+P t)
  have hP : P (t+T)=P T+B (P t) := actual_viterbo_primitive_translation J hJ k T f hf hp t
  rw [hP,←add_assoc,h0,←map_add,show (-k)*(t+T)=(-k)*t+(-(k*T)) by ring,
    actual_viterbo_rotation_apply_add J hJ]
  change actualViterboRotation J ((-k)*t)
    (actualViterboRotation J (-(k*T)) (actualViterboRotation J (k*T) (x₀+P t)))=_
  rw [actual_viterbo_rotation_left_inverse J hJ]

/-- The Viterbo operator's exact nonresonant C∞ inverse on the
original periodic smooth curves, not a weak/Sobolev assertion. -/
theorem actual_viterbo_smooth_periodic_inverse_correct (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (k T : ℝ)
    (hn : Real.cos (k*T)≠1 ∨ Real.sin (k*T)≠0)
    (f : ℝ→E) (hf : ContDiff ℝ ∞ f) (hp : Periodic f T) :
    ContDiff ℝ ∞ (actualViterboPeriodicInverse J k T f) ∧
      Periodic (actualViterboPeriodicInverse J k T f) T ∧
      ∀ t,-J (deriv (actualViterboPeriodicInverse J k T f) t)+
        k • actualViterboPeriodicInverse J k T f t=f t := by
  refine ⟨actual_viterbo_periodic_inverse_smooth J k T f hf,
    actual_viterbo_periodic_inverse_periodic J hJ k T hn f hf hp,?_⟩
  intro t
  rw [(actual_viterbo_periodic_inverse_derivative J hJ k T f hf t).deriv,
    map_sub,map_smul,hJ,hJ]
  module

#print axioms actual_viterbo_primitive_translation
#print axioms actual_viterbo_periodic_inverse_derivative
#print axioms actual_viterbo_smooth_periodic_inverse_correct
end CannasHarness.Smooth.Ch11ViterboActualSmoothPeriodicInverse

