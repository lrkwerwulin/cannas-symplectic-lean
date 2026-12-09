import CannasHarness.CodexAIGCChapter27EigenbasisParity

noncomputable section

namespace CannasHarness.Chapter27EigenbasisDiagonal

open scoped InnerProductSpace BigOperators
open Chapter27EigenbasisParity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Exact sum of squares with the native eigenvalues as weights. -/
theorem eigenbasis_hessian_diagonal (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (x : E) :
    let b := hT.eigenvectorBasis rfl
    ⟪T x, x⟫_ℝ = ∑ i, hT.eigenvalues rfl i * (b.repr x i)^2 := by
  let b := hT.eigenvectorBasis rfl
  change ⟪T x, x⟫_ℝ = ∑ i, hT.eigenvalues rfl i * (b.repr x i)^2
  rw [← b.sum_inner_mul_inner (T x) x]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm (b i) (T x), ← b.repr_apply_apply (T x), ← b.repr_apply_apply x]
  have h : b.repr (T x) i = hT.eigenvalues rfl i * b.repr x i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hT.eigenvectorBasis_apply_self_apply rfl x i
  rw [h]
  ring

/-- The actual spectral diagonalization has no zero weights when the
Hessian operator is injective, and its two signed weights have even counts. -/
theorem eigenbasis_nonzero_even_diagonal (J T : E →ₗ[ℝ] E)
    (hj : Function.Injective J) (ht : Function.Injective T)
    (hskew : ∀ u v, ⟪J u, v⟫_ℝ = -⟪u, J v⟫_ℝ)
    (hc : ∀ x, T (J x) = J (T x)) (hT : T.IsSymmetric) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
      (w : Fin (Module.finrank ℝ E) → ℝ),
      (∀ i, w i ≠ 0) ∧ (∀ x, ⟪T x, x⟫_ℝ = ∑ i, w i * (b.repr x i)^2) ∧
      Even ((Finset.univ.filter fun i ↦ w i < 0).card) ∧
      Even ((Finset.univ.filter fun i ↦ 0 < w i).card) := by
  refine ⟨hT.eigenvectorBasis rfl,hT.eigenvalues rfl,?_,eigenbasis_hessian_diagonal T hT,
    eigenbasis_even_signed_counts J T hj hskew hc hT⟩
  intro i hi
  have h := hT.apply_eigenvectorBasis rfl i
  rw [hi] at h
  have hz : T (hT.eigenvectorBasis rfl i) = 0 := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq, zero_smul] using h
  exact (hT.eigenvectorBasis rfl).toBasis.ne_zero i (ht (hz.trans (map_zero T).symm))

end CannasHarness.Chapter27EigenbasisDiagonal
