import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Const

/-! The derivative hypotheses for Palais–Smale are supplied by an
actual smooth compact perturbation of a prescribed quadratic
Hamiltonian. Construct the actual gradient by the real Riesz isometry. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 350000
noncomputable section
open Set Function Filter Topology InnerProductSpace
open scoped ContDiff NNReal ENNReal RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualQuadraticTailGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def actualViterboCompactGradient (f : E→ℝ) (x : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)

theorem actual_viterbo_compact_gradient_smooth_supported (f : E→ℝ)
    (hF : ContDiff ℝ ∞ f) (hS : HasCompactSupport f) :
    ContDiff ℝ 1 (actualViterboCompactGradient f) ∧
      HasCompactSupport (actualViterboCompactGradient f) ∧
      tsupport (actualViterboCompactGradient f)⊆tsupport f := by
  let T : StrongDual ℝ E→L[ℝ]E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hG : actualViterboCompactGradient f=T∘(fderiv ℝ f) := rfl
  have hcon : ContDiff ℝ 1 (actualViterboCompactGradient f) := by
    rw [hG]
    have hFD : ContDiff ℝ ∞ (fderiv ℝ f) := hF.fderiv_right (by rw [ENat.coe_top_add_one])
    exact T.contDiff.comp (hFD.of_le (by simp))
  have hSup : tsupport (actualViterboCompactGradient f)⊆tsupport (fderiv ℝ f) := by
    apply closure_mono
    intro x hx
    change T (fderiv ℝ f x)≠0 at hx
    change fderiv ℝ f x≠0
    intro h
    exact hx (by rw [h,map_zero])
  have hSpan : tsupport (actualViterboCompactGradient f)⊆tsupport f :=
    hSup.trans (tsupport_fderiv_subset (𝕜:=ℝ))
  exact ⟨hcon,(hS.fderiv ℝ).of_isClosed_subset isClosed_closure hSup,hSpan⟩

theorem actual_viterbo_compact_gradient_hasFDerivAt (f : E→ℝ)
    (hF : ContDiff ℝ ∞ f) (x : E) :
    HasFDerivAt f (innerSL ℝ (actualViterboCompactGradient f x)) x := by
  have he := (InnerProductSpace.toDual ℝ E).apply_symm_apply (fderiv ℝ f x)
  change innerSL ℝ (actualViterboCompactGradient f x)=fderiv ℝ f x at he
  rw [he]
  exact (hF.differentiable (by simp) x).hasFDerivAt

def actualViterboQuadraticTailHamiltonian (ell : ℝ≥0) (f : E→ℝ) (x : E) : ℝ :=
  f x+((ell:ℝ)/2)*‖x‖^2

def actualViterboQuadraticTailGradient (ell : ℝ≥0) (f : E→ℝ) (x : E) : E :=
  actualViterboCompactGradient f x+(ell:ℝ)•x

theorem actual_viterbo_quadratic_tail_analytic_hypotheses (ell : ℝ≥0) (f : E→ℝ)
    (hF : ContDiff ℝ ∞ f) (hS : HasCompactSupport f) :
    let H := actualViterboQuadraticTailHamiltonian ell f
    let p := actualViterboQuadraticTailGradient ell f
    (∀ x,HasFDerivAt H (innerSL ℝ (p x)) x) ∧
      (∃ L : ℝ≥0,LipschitzWith L p) ∧ (∃ B : ℝ,∀x,‖p x-(ell:ℝ)•x‖≤B) ∧
      (∀ x∉tsupport f, H x=((ell:ℝ)/2)*‖x‖^2 ∧ p x=(ell:ℝ)•x) := by
  let q := actualViterboCompactGradient f
  let H := actualViterboQuadraticTailHamiltonian ell f
  let p := actualViterboQuadraticTailGradient ell f
  obtain ⟨hqC,hqK,hqS⟩ := actual_viterbo_compact_gradient_smooth_supported f hF hS
  have hEq (x : E) : p x-(ell:ℝ)•x=q x := by dsimp [p,actualViterboQuadraticTailGradient,q]; abel
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    have hq := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul ((ell:ℝ)/2))
    have h := (actual_viterbo_compact_gradient_hasFDerivAt f hF x).add hq
    have he : innerSL ℝ (q x)+((ell:ℝ)/2)•(2•innerSL ℝ x)=innerSL ℝ (p x) := by
      apply ContinuousLinearMap.ext
      intro v
      simp [p,actualViterboQuadraticTailGradient,q,smul_eq_mul,two_smul]
      ring
    exact he ▸ h
  · obtain ⟨L,hL⟩ := hqC.lipschitzWith_of_hasCompactSupport hqK (by norm_num)
    refine ⟨L+ell,?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hb := hL.dist_le_mul x y
    rw [dist_eq_norm,dist_eq_norm] at hb
    rw [dist_eq_norm,dist_eq_norm]
    change ‖q x+(ell:ℝ)•x-(q y+(ell:ℝ)•y)‖≤((L+ell:ℝ≥0):ℝ)*‖x-y‖
    have he : q x+(ell:ℝ)•x-(q y+(ell:ℝ)•y)=(q x-q y)+(ell:ℝ)•(x-y) := by
      rw [smul_sub]; abel
    rw [he]
    calc
      _≤‖q x-q y‖+‖(ell:ℝ)•(x-y)‖ := norm_add_le _ _
      _≤(L:ℝ)*‖x-y‖+(ell:ℝ)*‖x-y‖ := by
        have hEll : ‖(ell:ℝ)‖=(ell:ℝ) := Real.norm_of_nonneg (NNReal.coe_nonneg ell)
        rw [norm_smul,hEll]
        exact add_le_add_left hb _
      _=_ := by rw [NNReal.coe_add,add_mul]
  · obtain ⟨B,hB⟩ := hqK.exists_bound_of_continuous hqC.continuous
    exact ⟨B,fun x=>by rw [hEq]; exact hB x⟩
  · intro x hx
    have h0 : f x=0 := by
      by_contra hn
      exact hx (subset_closure hn)
    have hq0 : q x=0 := by
      by_contra hn
      exact hx (hqS (subset_closure hn))
    change f x+((ell:ℝ)/2)*‖x‖^2=((ell:ℝ)/2)*‖x‖^2 ∧ q x+(ell:ℝ)•x=(ell:ℝ)•x
    simp only [h0,hq0,zero_add,and_self]

#print axioms actual_viterbo_compact_gradient_smooth_supported
#print axioms actual_viterbo_quadratic_tail_analytic_hypotheses
end CannasHarness.Smooth.Ch11ViterboActualQuadraticTailGradient
