import CannasHarness.CodexAIGCChapter27NormalWeightRescale

set_option autoImplicit false
namespace CannasHarness.Smooth.Ch27NormalSignSplit

open scoped BigOperators
open Ch27NormalWeightRescale

/-- A nondegenerate diagonal expression in genuine linear coordinates
can be made into a difference of squared Euclidean norms. The two
factor ranks are the actual counts of the positive and negative
coefficients. -/
theorem exists_euclidean_split_of_diagonal {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (e : E ≃ₗ[ℝ] (ι → ℝ))
    (w : ι → ℝ) (hw : ∀ i, w i ≠ 0) :
    ∃ p n : ℕ,
    ∃ S : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n),
      Nonempty (Fin p ≃ {i : ι // 0 < w i}) ∧
      Nonempty (Fin n ≃ {i : ι // w i < 0}) ∧
      ∀ x, (∑ i, w i * (e x i)^2) = ‖(S x).1‖ ^ 2 - ‖(S x).2‖ ^ 2 := by
  classical
  obtain ⟨f, hf⟩ := exists_linearEquiv_signed_rescale e w hw
  let P := {i : ι // 0 < w i}
  let N := {i : ι // ¬ 0 < w i}
  let p := Fintype.card P
  let n := Fintype.card N
  let ep : Fin p ≃ P := (Fintype.equivFin P).symm
  let en : Fin n ≃ N := (Fintype.equivFin N).symm
  let g : Fin p ⊕ Fin n ≃ ι := (Equiv.sumCongr ep en).trans (Equiv.sumCompl (fun i ↦ 0 < w i))
  let G : (ι → ℝ) ≃ₗ[ℝ] ((Fin p ⊕ Fin n) → ℝ) :=
    LinearEquiv.piCongrLeft' ℝ (fun _ : ι ↦ ℝ) g.symm
  let T := LinearEquiv.sumPiEquivProdPi ℝ (Fin p) (Fin n) (fun _ ↦ ℝ)
  let U : ((Fin p → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n)) :=
    (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.prodCongr
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let S := f.trans (G.trans (T.trans U))
  let j : N ≃ {i : ι // w i < 0} :=
    Equiv.subtypeEquivRight (fun i ↦
      ⟨fun h ↦ lt_of_le_of_ne (le_of_not_gt h) (hw i), fun h ↦ not_lt_of_ge h.le⟩)
  refine ⟨p,n,S,⟨ep⟩,⟨en.trans j⟩,?_⟩
  intro x
  rw [hf, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← g.sum_comp,
    Fintype.sum_sum_type]
  have hp (i : Fin p) : 0 < w (g (.inl i)) := (ep i).property
  have hn (i : Fin n) : ¬ 0 < w (g (.inr i)) := (en i).property
  change (∑ i : Fin p, (if 0 < w (g (.inl i)) then (1 : ℝ) else -1) * (f x (g (.inl i)))^2)
    + (∑ i : Fin n, (if 0 < w (g (.inr i)) then (1 : ℝ) else -1) * (f x (g (.inr i)))^2)
    = (∑ i : Fin p, (f x (g (.inl i)))^2) - ∑ i : Fin n, (f x (g (.inr i)))^2
  simp only [hp, hn, if_pos, if_false, one_mul, neg_one_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
end CannasHarness.Smooth.Ch27NormalSignSplit
