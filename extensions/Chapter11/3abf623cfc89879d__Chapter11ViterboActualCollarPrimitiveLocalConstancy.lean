import CannasHarness.Chapter11ViterboActualCollarOrientationNormalization
import Mathlib.Analysis.Calculus.MeanValue

/-! A band-limited exact one-form gives the local constancy needed by
the collar endpoint argument. The proof uses actual mean-value
rigidity on sufficiently small norm balls, not a postulated label. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 280000
noncomputable section
open Set Function Filter Topology Metric

namespace CannasHarness.Smooth.Ch11ViterboActualCollarPrimitiveLocalConstancy
open Ch11ViterboActualCollarOrientationNormalization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actual_viterbo_fderiv_zero_near_implies_same_local_value
    (f : E→ℝ) (hf : Differentiable ℝ f) (x : E)
    (hz : ∀ᶠ y in 𝓝 x,fderiv ℝ f y=0) :
    f=ᶠ[𝓝 x] fun _=>f x := by
  obtain ⟨r,hr,hU⟩ := Metric.mem_nhds_iff.mp hz
  have hEq : EqOn (fderiv ℝ f) 0 (ball x r) := fun y hy=>hU hy
  filter_upwards [ball_mem_nhds x hr] with y hy
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball x r).isPreconnected
    hf.differentiableOn hEq hy (mem_ball_self hr)

theorem actual_viterbo_collar_exact_primitive_orients_with_zero_outside_derivative
    (f : E→ℝ) (hf : Differentiable ℝ f) {U O : Set E}
    (hU : IsOpen U) (hUN : U.Nonempty)
    (hInner : ∀x∈U,f x∈Icc (0:ℝ) 1)
    (hFront : ∀ x∈frontier U,f x=0 ∨ f x=1)
    (hDiff : ∀ x∉closure U,fderiv ℝ f x=0)
    (hO : IsPreconnected O) (hON : O.Nonempty) (hDisj : O⊆Uᶜ)
    (hZero : ∃ x,f=ᶠ[𝓝 x] (fun _=>0)) (hOne : ∃x,f=ᶠ[𝓝 x] (fun _=>1)) :
    ∃ g : E→ℝ,(g=f ∨ g=(fun x=>1-f x)) ∧ Continuous g ∧ EqOn g (fun _=>1) O ∧
      (∀x,g x∈Icc (0:ℝ) 1) ∧ (∀x,g x∈Ioo (0:ℝ) 1→x∈U) ∧
      ∃x,g=ᶠ[𝓝 x] (fun _=>0) := by
  have hC (x : E) (hx : x∉closure U) : f=ᶠ[𝓝 x] (fun _=>f x) := by
    have he : ∀ᶠ y in 𝓝 x,y∉closure U := isClosed_closure.isOpen_compl.mem_nhds hx
    exact actual_viterbo_fderiv_zero_near_implies_same_local_value f hf x (he.mono hDiff)
  exact actual_viterbo_collar_height_global_orientation f hf.continuous hU hUN
    hInner hFront hC hO hON hDisj hZero hOne

#print axioms actual_viterbo_fderiv_zero_near_implies_same_local_value
#print axioms actual_viterbo_collar_exact_primitive_orients_with_zero_outside_derivative
end CannasHarness.Smooth.Ch11ViterboActualCollarPrimitiveLocalConstancy

