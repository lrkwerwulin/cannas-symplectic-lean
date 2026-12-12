import CannasHarness.Chapter11ViterboActualStrongShiftTaylor

/-! Actual quantitative gradient descent and the positive gradient
lower bound on a Palais–Smale strip at a regular level. These are
analytical ingredients for the remaining linking step. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology Metric
open scoped NNReal RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualGradientDescent
open Ch11ViterboActualStrongShiftTaylor
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def actualViterboGradientStep (p : E→E) (τ : ℝ) (x : E) : E := x-τ•p x

theorem actual_viterbo_gradient_descent_step (f : E→ℝ) (p : E→E)
    (hD : ∀x,HasFDerivAt f (innerSL ℝ (p x)) x)
    {L : ℝ≥0} (hL : LipschitzWith L p)
    (τ : ℝ) (hτ : 0≤τ) (hB : (L:ℝ)*τ≤1) (x : E) :
    f (actualViterboGradientStep p τ x)≤f x-(τ/2)*‖p x‖^2 := by
  let v := -(τ•p x)
  have hV : x+v=actualViterboGradientStep p τ x := by rw [actualViterboGradientStep,sub_eq_add_neg]
  have hI : inner ℝ (p x) v= -τ*‖p x‖^2 := by
    change inner ℝ (p x) (-(τ•p x))=_
    rw [inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    ring
  have hNorm : ‖v‖^2=τ^2*‖p x‖^2 := by
    change ‖-(τ•p x)‖^2=_
    rw [norm_neg,norm_smul,Real.norm_of_nonneg hτ,mul_pow]
  have hA := actual_viterbo_exact_half_taylor_bound f p hD hL x v
  have hE : f (x+v)-f x-inner ℝ (p x) v≤((L:ℝ)/2)*‖v‖^2 :=
    (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at hA)
  have hMul := mul_le_mul_of_nonneg_right hB (mul_nonneg (div_nonneg hτ (by norm_num : (0:ℝ)≤2)) (sq_nonneg ‖p x‖))
  have hFinal : ((L:ℝ)/2)*(τ^2*‖p x‖^2)≤(τ/2)*‖p x‖^2 := by
    calc
      ((L:ℝ)/2)*(τ^2*‖p x‖^2)=(L:ℝ)*τ*(τ/2*‖p x‖^2) := by ring
      _≤1*(τ/2*‖p x‖^2) := hMul
      _=_ := one_mul _
  rw [hV,hI,hNorm] at hE
  linarith only [hFinal,hE]

omit [InnerProductSpace ℝ E] in
theorem actual_viterbo_ps_regular_level_uniform_strip (f : E→ℝ) (p : E→E)
    (hf : Continuous f)
    (hPS : ∀ u : ℕ→E,Tendsto (p∘u) atTop (𝓝 0) →
      ∃ x : E,∃ σ : ℕ→ℕ,StrictMono σ ∧ Tendsto (u∘σ) atTop (𝓝 x) ∧ p x=0)
    (c : ℝ) (hReg : ∀x,f x=c→p x≠0) :
    ∃ δ b : ℝ,0<δ ∧ 0<b ∧ ∀x,|f x-c|≤δ→b≤‖p x‖ := by
  by_contra! h
  let b : ℕ→ℝ := fun n=>1/((n:ℝ)+1)
  have hb (n : ℕ) : 0<b n := div_pos zero_lt_one (by positivity)
  choose u hE hP using fun n : ℕ=>h (b n) (b n) (hb n) (hb n)
  have hUT : Tendsto (p∘u) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _=>norm_nonneg _) (fun n=>(hP n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have hUF : Tendsto (f∘u) atTop (𝓝 c) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _=>dist_nonneg) (fun n=>?_) tendsto_one_div_add_atTop_nhds_zero_nat
    exact (Real.dist_eq (f (u n)) c).trans_le (hE n)
  obtain ⟨x,σ,hσ,hLim,hPx⟩ := hPS u hUT
  have h1 : Tendsto (fun n=>f (u (σ n))) atTop (𝓝 (f x)) :=
    (hf.continuousAt : ContinuousAt f x).tendsto.comp hLim
  have h2 : Tendsto (fun n=>f (u (σ n))) atTop (𝓝 c) := hUF.comp hσ.tendsto_atTop
  exact hReg x (tendsto_nhds_unique h1 h2) hPx

theorem actual_viterbo_gradient_equivariant_under_isometry (f : E→ℝ) (p : E→E)
    (hD : ∀x,HasFDerivAt f (innerSL ℝ (p x)) x)
    (e : E≃ₗᵢ[ℝ]E) (hInv : ∀x,f (e x)=f x) (x : E) : p (e x)=e (p x) := by
  let A := e.toContinuousLinearEquiv.toContinuousLinearMap
  have hE : f∘A=f := funext hInv
  have hh : HasFDerivAt (f∘A) ((innerSL ℝ (p (e x))).comp A) x :=
    (hD (e x)).comp x A.hasFDerivAt
  rw [hE] at hh
  have he := hh.unique (hD x)
  let w := p (e x)-e (p x)
  let v := e.symm w
  have hv : e v=w := e.apply_symm_apply w
  have hG : inner ℝ (p (e x)) (e v)=inner ℝ (p x) v :=
    congrArg (fun B : E→L[ℝ]ℝ=>B v) he
  have hV : inner ℝ (e (p x)) (e v)=inner ℝ (p x) v := e.inner_map_map _ _
  have hZero : inner ℝ w w=0 := by
    calc
      inner ℝ w w=inner ℝ w (e v) := congrArg (inner ℝ w) hv.symm
      _=0 := by
        change inner ℝ (p (e x)-e (p x)) (e v)=0
        rw [inner_sub_left,hG,hV,sub_self]
  have hw : w=0 := (inner_self_eq_zero.mp hZero)
  exact sub_eq_zero.mp hw

#print axioms actual_viterbo_gradient_descent_step
#print axioms actual_viterbo_ps_regular_level_uniform_strip
#print axioms actual_viterbo_gradient_equivariant_under_isometry
end CannasHarness.Smooth.Ch11ViterboActualGradientDescent
