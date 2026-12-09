import CannasHarness.CodexAIGCChapter27CanonicalNormalParity

set_option autoImplicit false

namespace CannasHarness.Smooth.Ch27SignedHeightPolarization

open scoped BigOperators
open Ch27CanonicalNormalParity

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Polarize the diagonal identity for the half-Hessian in actual
signed coordinates. No change-of-basis matrix is part of the hypotheses. -/
theorem bilinear_of_signed_diagonal {ι : Type*} [Fintype ι]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (L : E →ₗ[ℝ] (ι → ℝ)) (d : ι → ℝ)
    (hs : ∀ x y, B x y = B y x)
    (hq : ∀ x, (2⁻¹ : ℝ) * B x x = ∑ k, d k * L x k ^ 2)
    (x y : E) : (2⁻¹ : ℝ) * B x y = ∑ k, d k * L x k * L y k := by
  have hL (k : ι) : L (x + y) k = L x k + L y k := by rw [map_add]; rfl
  have hqxy := hq (x + y)
  rw [show (∑ k, d k * L (x + y) k ^ 2) =
      (∑ k, d k * L x k ^ 2) + (∑ k, d k * L y k ^ 2) +
        2 * (∑ k, d k * L x k * L y k) by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [hL]
      ring] at hqxy
  simp only [map_add, LinearMap.add_apply, hs y x] at hqxy
  rw [← hq x, ← hq y] at hqxy
  linarith

/-- The columns of the congruence matrix are the actual coordinate
vectors of the supplied source tuples. -/
theorem matrix_congruence_of_signed_diagonal {p n : ℕ}
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (L : E →ₗ[ℝ] ((Fin p ⊕ Fin n) → ℝ)) (b : (Fin p ⊕ Fin n) → E)
    (hs : ∀ x y, B x y = B y x)
    (hq : ∀ x, (2⁻¹ : ℝ) * B x x =
      ∑ k, (Sum.elim (fun _ : Fin p ↦ (1 : ℝ)) (fun _ : Fin n ↦ -1) k) * L x k ^ 2) :
    let C : Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℝ := Matrix.of (fun i j ↦ L (b j) i)
    (2⁻¹ : ℝ) • Matrix.of (fun i j ↦ B (b i) (b j)) = C.transpose *
      Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0 (-1 : Matrix (Fin n) (Fin n) ℝ) * C := by
  classical
  let d : Fin p ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  have hd : Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0
      (-1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal d := by
    rw [← Matrix.fromBlocks_diagonal]
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> simp [Matrix.one_apply, Matrix.diagonal_apply]
    split <;> simp
  dsimp only
  rw [hd, Matrix.mul_assoc]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [bilinear_of_signed_diagonal B L d hs hq]
  apply Finset.sum_congr rfl
  intro k _
  ring

end CannasHarness.Smooth.Ch27SignedHeightPolarization
