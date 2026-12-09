import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
open scoped BigOperators
namespace CannasHarness.Smooth.Ch27HessianFactorMatrix

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι] [DecidableEq ι]

/-- An actual bilinear Hamiltonian identity in a basis gives
B=ε AᵀJ with the genuine column convention on the generator matrix. -/
theorem matrix_factor_of_pairing_identity (b : Module.Basis ι ℝ E)
    (A : E →ₗ[ℝ] E) (Ω B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (ε : ℝ)
    (hB : ∀ x y, B x y = ε * Ω (A x) y) :
    Matrix.of (fun i j ↦ B (b i) (b j)) =
      ε • ((LinearMap.toMatrix b b A).transpose * Matrix.of (fun i j ↦ Ω (b i) (b j))) := by
  ext i j
  change B (b i) (b j) = ε * ∑ k, (LinearMap.toMatrix b b A) k i * Ω (b k) (b j)
  rw [hB]
  congr 1
  let w := A (b i)
  calc
    Ω w (b j) = Ω (∑ k, (b.repr w k) • b k) (b j) :=
      congrArg (fun y : E ↦ Ω y (b j)) (b.sum_repr w).symm
    _ = ∑ k, (LinearMap.toMatrix b b A) k i * Ω (b k) (b j) := by
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.toMatrix_apply, w]

end CannasHarness.Smooth.Ch27HessianFactorMatrix
