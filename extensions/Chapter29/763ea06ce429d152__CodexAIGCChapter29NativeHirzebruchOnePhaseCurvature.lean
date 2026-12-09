import CannasHarness.CodexAIGCChapter29NativeHirzebruchOneLiftCurvature

/-! Actual finite-dimensional gauge calculation for normalized
homogeneous lifts. A varying circle multiplier preserves the
curvature, because its derivative is tangent to the unit circle and
the derivative of the original lift is tangent to the unit sphere. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff BigOperators
open CannasHarness.Smooth CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

def hirzComplexMetricPairing (z w : ℂ) : ℝ := z.re*w.re + z.im*w.im

theorem hirzPhaseDerivative_eq (c h : ℂ) (hc : Complex.normSq c = 1)
    (hT : hirzComplexMetricPairing c h = 0) :
    h = c * (Complex.I * (hirzComplexPairing c h : ℂ)) := by
  let d := (starRingEnd ℂ) c
  have hd : c*d = 1 := by rw [show c*d = c*(starRingEnd ℂ) c from rfl,Complex.mul_conj,hc,Complex.ofReal_one]
  have hI : d*h = Complex.I * (hirzComplexPairing c h : ℂ) := by
    apply Complex.ext
    · simp only [d,Complex.mul_re,Complex.conj_re,Complex.conj_im,
        Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
      unfold hirzComplexMetricPairing at hT
      linarith only [hT]
    · simp only [d,Complex.mul_im,Complex.conj_re,Complex.conj_im,
        Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,hirzComplexPairing]
      ring
  calc
    h = (c*d)*h := by rw [hd,one_mul]
    _ = c*(d*h) := mul_assoc _ _ _
    _ = _ := by rw [hI]

theorem hirzComplexPairing_unitMul (c a b : ℂ) :
    hirzComplexPairing (c*a) (c*b) = Complex.normSq c*hirzComplexPairing a b := by
  simp only [hirzComplexPairing,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

private theorem hirzPhaseGauge_pair (c C D z a b : ℂ) (hc : Complex.normSq c = 1)
    (hC : hirzComplexMetricPairing c C = 0) (hD : hirzComplexMetricPairing c D = 0) :
    hirzComplexPairing (C*z+c*a) (D*z+c*b) =
      hirzComplexPairing a b + hirzComplexPairing c D * hirzComplexMetricPairing z a -
        hirzComplexPairing c C * hirzComplexMetricPairing z b := by
  conv_lhs =>
    arg 1
    rw [hirzPhaseDerivative_eq c C hc hC]
  conv_lhs =>
    arg 2
    rw [hirzPhaseDerivative_eq c D hc hD]
  rw [show c*(Complex.I*(hirzComplexPairing c C:ℂ))*z+c*a =
      c*(Complex.I*(hirzComplexPairing c C:ℂ)*z+a) by ring,
    show c*(Complex.I*(hirzComplexPairing c D:ℂ))*z+c*b =
      c*(Complex.I*(hirzComplexPairing c D:ℂ)*z+b) by ring,
    hirzComplexPairing_unitMul,hc,one_mul]
  simp only [hirzComplexMetricPairing,hirzComplexPairing,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

section Germ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem hirzNormSq_hasFDerivAt {f : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt (fun t ↦ Complex.normSq (f t))
      ((2*(f x).re) • (Complex.reCLM.comp (fderiv ℝ f x)) +
        (2*(f x).im) • (Complex.imCLM.comp (fderiv ℝ f x))) x := by
  let re := Complex.reCLM.comp (fderiv ℝ f x)
  let im := Complex.imCLM.comp (fderiv ℝ f x)
  have hre := Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have him := Complex.imCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have h := (hre.mul hre).add (him.mul him)
  change HasFDerivAt (fun t ↦ Complex.normSq (f t))
    ((2*(f x).re) • re + (2*(f x).im) • im) x
  have he : (fun t ↦ Complex.normSq (f t)) =
      (fun t ↦ (f t).re*(f t).re+(f t).im*(f t).im) := funext fun _ ↦ Complex.normSq_apply _
  have hD : ((2*(f x).re) • re + (2*(f x).im) • im) =
      ((f x).re • re + (f x).re • re) + ((f x).im • im + (f x).im • im) := by
    ext v
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  rw [he,hD]
  exact h

theorem hirzNormSq_fderiv_eval {f : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) :
    fderiv ℝ (fun t ↦ Complex.normSq (f t)) x v =
      2*hirzComplexMetricPairing (f x) (fderiv ℝ f x v) := by
  rw [(hirzNormSq_hasFDerivAt hf).fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply,Complex.imCLM_apply,hirzComplexMetricPairing]
  ring

private theorem hirzPhaseTangency {c : E → ℂ} {x : E}
    (hc : DifferentiableAt ℝ c x) (hu : (fun t ↦ Complex.normSq (c t)) =ᶠ[𝓝 x] fun _ ↦ 1)
    (v : E) : hirzComplexMetricPairing (c x) (fderiv ℝ c x v) = 0 := by
  have h := hirzNormSq_fderiv_eval hc v
  rw [hu.fderiv_eq,fderiv_const_apply,zero_apply] at h
  linarith only [h]

private theorem hirzPhaseCoord_fderiv (n : ℕ) {q : E → HopfCoords n} {x : E}
    (hq : DifferentiableAt ℝ q x) (i : Fin (n+1)) :
    HasFDerivAt (fun t ↦ q t i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) ↦ ℂ) i).comp
        (fderiv ℝ q x)) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) ↦ ℂ) i).hasFDerivAt.comp x hq.hasFDerivAt

private theorem hirzUnitTangency (n : ℕ) {q : E → HopfCoords n} {x : E}
    (hq : DifferentiableAt ℝ q x)
    (hu : (fun t ↦ ∑ i, Complex.normSq (q t i)) =ᶠ[𝓝 x] fun _ ↦ 1) (v : E) :
    (∑ i, hirzComplexMetricPairing (q x i) (fderiv ℝ q x v i)) = 0 := by
  let F (i : Fin (n+1)) (t : E) := Complex.normSq (q t i)
  have hF (i : Fin (n+1)) : DifferentiableAt ℝ (F i) x :=
    (hirzNormSq_hasFDerivAt (hirzPhaseCoord_fderiv n hq i).differentiableAt).differentiableAt
  have h := fderiv_fun_sum (u := (Finset.univ : Finset (Fin (n+1)))) (fun i _ ↦ hF i)
  have hG : fderiv ℝ (fun t ↦ ∑ i, F i t) x = 0 := hu.fderiv_eq.trans (fderiv_const_apply _)
  rw [hG] at h
  have hh := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) h
  change 0 = (∑ i, fderiv ℝ (F i) x) v at hh
  rw [sum_apply] at hh
  have he (i : Fin (n+1)) :
      fderiv ℝ (F i) x v = 2*hirzComplexMetricPairing (q x i) (fderiv ℝ q x v i) := by
    exact (hirzNormSq_fderiv_eval (hirzPhaseCoord_fderiv n hq i).differentiableAt v).trans
      (by rw [(hirzPhaseCoord_fderiv n hq i).fderiv]; rfl)
  simp only [he,← Finset.mul_sum] at hh
  linarith only [hh]

theorem hirzComplexCurvature_pullback_eval (n : ℕ) (f : E → HopfCoords n) (x a b : E) :
    Form.eval₂ (Form.pullback (E := E) f (hirzComplexCurvature n)) x a b =
      ∑ i, hirzComplexPairing (fderiv ℝ f x a i) (fderiv ℝ f x b i) := by
  change hirzFlatCoeff (Form.pullback (E := E) f (hirzComplexCurvature n)) x ![a,b] = _
  rw [hirzFlat_pullbackValue]
  change hirzFlatCoeff (hirzComplexCurvature n) (f x) (⇑(fderiv ℝ f x) ∘ ![a,b]) = _
  have h : ⇑(fderiv ℝ f x) ∘ ![a,b] = ![fderiv ℝ f x a,fderiv ℝ f x b] := by
    funext j; fin_cases j <;> rfl
  rw [h]
  exact hirzComplexCurvature_eval n _ _ _

/-- Germ-invariant true flat curvature under a differentiable
position-dependent unit phase. -/
theorem hirzComplexCurvature_phase_germ (n : ℕ) (q : E → HopfCoords n) (c : E → ℂ) (x : E)
    (hq : DifferentiableAt ℝ q x) (hc : DifferentiableAt ℝ c x)
    (hu : (fun t ↦ ∑ i, Complex.normSq (q t i)) =ᶠ[𝓝 x] fun _ ↦ 1)
    (hC : (fun t ↦ Complex.normSq (c t)) =ᶠ[𝓝 x] fun _ ↦ 1) :
    Form.pullback (E := E) (fun t ↦ c t • q t) (hirzComplexCurvature n) x =
      Form.pullback (E := E) q (hirzComplexCurvature n) x := by
  apply ContinuousAlternatingMap.ext
  intro w
  have hw : (![w 0,w 1] : Fin 2 → TangentSpace 𝓘(ℝ,E) x) = w := by
    funext j; fin_cases j <;> rfl
  rw [← hw]
  let a : E := w 0
  let b : E := w 1
  let p : E → HopfCoords n := fun t ↦ c t • q t
  change Form.eval₂ (Form.pullback (E := E) p (hirzComplexCurvature n)) x a b =
    Form.eval₂ (Form.pullback (E := E) q (hirzComplexCurvature n)) x a b
  rw [hirzComplexCurvature_pullback_eval,hirzComplexCurvature_pullback_eval]
  have hpe : DifferentiableAt ℝ p x := hc.smul hq
  have hp (i : Fin (n+1)) (v : E) :
      fderiv ℝ p x v i = fderiv ℝ c x v * q x i + c x * fderiv ℝ q x v i := by
    have e := congrArg (fun L : E →L[ℝ] ℂ ↦ L v) (hirzPhaseCoord_fderiv n hpe i).fderiv
    have d := congrArg (fun L : E →L[ℝ] ℂ ↦ L v)
      (hc.hasFDerivAt.mul (hirzPhaseCoord_fderiv n hq i)).fderiv
    change fderiv ℝ ((fun t ↦ c t)*(fun t ↦ q t i)) x v = fderiv ℝ p x v i at e
    rw [d] at e
    change c x * fderiv ℝ q x v i + q x i * fderiv ℝ c x v = _ at e
    rw [← e]
    ring
  simp only [hp,hirzPhaseGauge_pair _ _ _ _ _ _ hC.eq_of_nhds
    (hirzPhaseTangency hc hC a) (hirzPhaseTangency hc hC b)]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    hirzUnitTangency n hq hu a,hirzUnitTangency n hq hu b,mul_zero,mul_zero,add_zero,sub_zero]

end Germ

end CannasHarness.Delzant.Ch29Hirzebruch
