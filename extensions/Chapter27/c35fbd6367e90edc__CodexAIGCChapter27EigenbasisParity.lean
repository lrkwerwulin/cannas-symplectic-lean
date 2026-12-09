import CannasHarness.CodexAIGCChapter27SkewInvariantParity
import Mathlib.Analysis.InnerProductSpace.Spectrum

noncomputable section

namespace CannasHarness.Chapter27EigenbasisParity

open scoped InnerProductSpace BigOperators
open Chapter27SkewInvariantParity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every actual eigenvalue of a metric-symmetric operator commuting with
an injective skew operator has even multiplicity in the spectral eigenbasis. -/
theorem eigenvalue_even_multiplicity (J T : E →ₗ[ℝ] E)
    (hj : Function.Injective J) (hskew : ∀ u v, ⟪J u, v⟫_ℝ = -⟪u, J v⟫_ℝ)
    (hComm : ∀ x, T (J x) = J (T x)) (hT : T.IsSymmetric) (r : ℝ) :
    letI := Classical.decEq ℝ
    Even ((Finset.univ.filter fun i ↦ hT.eigenvalues rfl i = r).card) := by
  classical
  have hc : (Finset.univ.filter fun i ↦ hT.eigenvalues rfl i = r).card =
      Module.finrank ℝ (Module.End.eigenspace T r) := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hT.card_filter_eigenvalues_eq rfl r
  rw [hc]
  apply even_finrank_invariant J hj hskew
  intro x hx
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  rw [hComm, hx, map_smul]

private theorem even_of_each_fiber {ι : Type*} [Fintype ι] (f : ι → ℝ) (p : ℝ → Prop)
    (hm : letI := Classical.decEq ℝ; ∀ r, Even ((Finset.univ.filter fun i ↦ f i = r).card)) :
    letI := Classical.propDecidable
    Even ((Finset.univ.filter fun i ↦ p (f i)).card) := by
  classical
  let s := Finset.univ.filter fun i ↦ p (f i)
  change Even s.card
  rw [Finset.card_eq_sum_card_image f s]
  have he : ∀ r ∈ s.image f, Even ((s.filter fun i ↦ f i = r).card) := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    have hp : p (f i) := (Finset.mem_filter.mp hi).2
    suffices h : s.filter (fun j ↦ f j = f i) = Finset.univ.filter (fun j ↦ f j = f i) by
      rw [h]
      exact hm (f i)
    ext j
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h ↦ ⟨h ▸ hp,h⟩⟩
  generalize hx : s.image f = t at he ⊢
  clear hx
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ht ih =>
    rw [Finset.sum_insert ht]
    exact (he _ (Finset.mem_insert_self _ _)).add
      (ih fun r hr ↦ he r (Finset.mem_insert_of_mem hr))

/-- The algebraic counts of positive and negative diagonal entries in
the genuine spectral eigenbasis are even, without supplied diagonal data. -/
theorem eigenbasis_even_signed_counts (J T : E →ₗ[ℝ] E)
    (hj : Function.Injective J) (hskew : ∀ u v, ⟪J u, v⟫_ℝ = -⟪u, J v⟫_ℝ)
    (hComm : ∀ x, T (J x) = J (T x)) (hT : T.IsSymmetric) :
    Even ((Finset.univ.filter fun i ↦ hT.eigenvalues rfl i < 0).card) ∧
      Even ((Finset.univ.filter fun i ↦ 0 < hT.eigenvalues rfl i).card) :=
  ⟨even_of_each_fiber _ (fun r ↦ r < 0) (eigenvalue_even_multiplicity J T hj hskew hComm hT),
    even_of_each_fiber _ (fun r ↦ 0 < r) (eigenvalue_even_multiplicity J T hj hskew hComm hT)⟩

end CannasHarness.Chapter27EigenbasisParity
