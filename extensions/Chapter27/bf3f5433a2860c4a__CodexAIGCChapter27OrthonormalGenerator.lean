import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false

namespace CannasHarness.Smooth.Ch27OrthonormalGenerator

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

/-- The actual matrix in an orthonormal basis of the supplied
positive metric is skew and nonsingular. -/
theorem skew_and_det_ne_zero_toMatrix (b : OrthonormalBasis ι ℝ E)
    (A : E →ₗ[ℝ] E) (hA : ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y))
    (hAi : Function.Injective A) :
    let M := LinearMap.toMatrix b.toBasis b.toBasis A
    M.transpose = -M ∧ M.det ≠ 0 := by
  let M := LinearMap.toMatrix b.toBasis b.toBasis A
  change M.transpose = -M ∧ M.det ≠ 0
  have hM (i j : ι) : M i j = inner ℝ (b i) (A (b j)) := by
    change LinearMap.toMatrix b.toBasis b.toBasis A i j = inner ℝ (b i) (A (b j))
    rw [LinearMap.toMatrix_apply]
    exact b.repr_apply_apply _ _
  refine ⟨?_, ?_⟩
  · ext i j
    change M j i = -M i j
    rw [hM,hM]
    calc
      inner ℝ (b j) (A (b i)) = inner ℝ (A (b i)) (b j) := real_inner_comm _ _
      _ = -inner ℝ (b i) (A (b j)) := hA _ _
  · change (LinearMap.toMatrix b.toBasis b.toBasis A).det ≠ 0
    rw [LinearMap.det_toMatrix]
    exact fun h ↦ (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr hAi)

end CannasHarness.Smooth.Ch27OrthonormalGenerator
