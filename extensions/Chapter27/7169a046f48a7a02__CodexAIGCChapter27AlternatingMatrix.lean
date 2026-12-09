import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
open scoped BigOperators
namespace CannasHarness.Smooth.Ch27AlternatingMatrix

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι] [DecidableEq ι]

/-- The real coordinate matrix of the actual alternating, nondegenerate
normal form is skew and nonsingular on the same chosen basis. -/
theorem alternating_matrix_skew_nonsingular (b : Module.Basis ι ℝ E)
    (Ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hΩ : ∀ x y, Ω x y = -Ω y x)
    (hnd : ∀ x, (∀ y, Ω x y = 0) → x = 0) :
    let J : Matrix ι ι ℝ := Matrix.of (fun i j ↦ Ω (b i) (b j))
    J.transpose = -J ∧ J.det ≠ 0 := by
  let J : Matrix ι ι ℝ := Matrix.of (fun i j ↦ Ω (b i) (b j))
  change J.transpose = -J ∧ J.det ≠ 0
  refine ⟨?_, ?_⟩
  · ext i j
    change Ω (b j) (b i) = -Ω (b i) (b j)
    exact hΩ _ _
  · intro hd
    obtain ⟨x,hx,hx'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    let y := b.equivFun.symm x
    have hy (j : ι) : b.repr y j = x j := by
      exact congrFun (b.equivFun.apply_symm_apply x) j
    have hz (i : ι) : Ω (b i) y = 0 := by
      have hzi : ∑ j, Ω (b i) (b j) * x j = 0 := congrFun hx' i
      calc
        Ω (b i) y = Ω (b i) (∑ j, (b.repr y j) • b j) := congrArg (Ω (b i)) (b.sum_repr y).symm
        _ = ∑ j, Ω (b i) (b j) * x j := by simp [hy,mul_comm]
        _ = 0 := hzi
    have hzero : Ω y = 0 := by
      apply b.ext
      intro i
      change Ω y (b i) = 0
      rw [hΩ y (b i),hz,neg_zero]
    apply hx
    have hy0 : y = 0 := hnd y (fun z ↦ congrArg (fun f : E →ₗ[ℝ] ℝ ↦ f z) hzero)
    exact b.equivFun.symm.injective (hy0.trans b.equivFun.symm.map_zero.symm)

end CannasHarness.Smooth.Ch27AlternatingMatrix
