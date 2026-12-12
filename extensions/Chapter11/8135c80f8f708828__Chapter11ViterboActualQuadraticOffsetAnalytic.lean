import CannasHarness.Chapter11ViterboActualQuadraticTailGradient

/-! An actual affine quadratic exterior supplies all convergence
and growth data even when its constant offset is needed to suppress
exterior action. The offset is retained in the original Hamiltonian,
not silently dropped from its action value. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 410000
noncomputable section
open Set Function Filter Topology Metric
open scoped ContDiff RealInnerProductSpace NNReal

namespace CannasHarness.Smooth.Ch11ViterboActualQuadraticOffsetAnalytic
open Ch11ViterboActualQuadraticTailGradient
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem actual_viterbo_actual_constant_offset_quadratic_analytic
    (H : E→ℝ) (p : E→E) (hH : ContDiff ℝ ∞ H)
    (hp : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x) (ell : ℝ≥0) (R D : ℝ)
    (hTail : ∀x,R≤‖x‖→H x=((ell:ℝ)/2)*‖x‖^2+D) :
    ∃ (L : ℝ≥0) (B C : ℝ),LipschitzWith L p ∧
      (∀x,‖p x-(ell:ℝ)•x‖≤B) ∧ (∀x,((ell:ℝ)/2)*‖x‖^2-C≤H x) := by
  let f : E→ℝ := fun x=>H x-((ell:ℝ)/2)*‖x‖^2-D
  have hf : ContDiff ℝ ∞ f :=
    (hH.sub (contDiff_const.mul (contDiff_norm_sq ℝ))).sub contDiff_const
  have hS : HasCompactSupport f := by
    change IsCompact (closure (Function.support f))
    apply (isCompact_closedBall (0:E) R).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    by_contra! hn
    change f x≠0 at hx
    apply hx
    change H x-((ell:ℝ)/2)*‖x‖^2-D=0
    rw [hTail x hn.le]
    ring
  obtain ⟨hD0,⟨L,hL⟩,⟨B,hB⟩,_⟩ := actual_viterbo_quadratic_tail_analytic_hypotheses ell f hf hS
  let H₀ := actualViterboQuadraticTailHamiltonian ell f
  let p₀ := actualViterboQuadraticTailGradient ell f
  have hEq : H=(fun x=>H₀ x+D) := by
    funext x
    change H x=(H x-((ell:ℝ)/2)*‖x‖^2-D)+((ell:ℝ)/2)*‖x‖^2+D
    ring
  have hDp (x : E) : HasFDerivAt H (innerSL ℝ (p₀ x)) x := by
    rw [hEq]
    exact (hD0 x).add_const D
  have hpEq : p=p₀ := by
    funext x
    apply (InnerProductSpace.toDual ℝ E).injective
    exact (hp x).unique (hDp x)
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuous hf.continuous
  refine ⟨L,B,M-D,?_,?_,?_⟩
  · rw [hpEq]
    exact hL
  · rw [hpEq]
    exact hB
  · intro x
    have hm : |f x|≤M := by simpa only [Real.norm_eq_abs] using hM x
    have hl := (abs_le.mp hm).1
    change -M≤H x-((ell:ℝ)/2)*‖x‖^2-D at hl
    linarith only [hl]

#print axioms actual_viterbo_actual_constant_offset_quadratic_analytic
end CannasHarness.Smooth.Ch11ViterboActualQuadraticOffsetAnalytic

