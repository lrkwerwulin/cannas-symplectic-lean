import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open QuadraticMap QuadraticForm

namespace CannasHarness.Linear.Ch27SignedNormalBlocks

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]

/-- A real nondegenerate quadratic form gives normalized Euclidean signed
blocks of exactly its intrinsic dimensions, not just equivalent inertia data. -/
theorem signedBlocks (Q : QuadraticForm ℝ M) (hQ : (associated (R := ℝ) Q).SeparatingLeft) :
    ∃ e : M ≃L[ℝ] (EuclideanSpace ℝ (Fin (sigPos Q)) × EuclideanSpace ℝ (Fin (sigNeg Q))),
      ∀ x : M, Q x = ‖(e x).1‖ ^ 2 - ‖(e x).2‖ ^ 2 := by
  classical
  obtain ⟨w, hw, ⟨s⟩⟩ := equivalent_one_neg_one_weighted_sum_squared Q hQ
  let I := Fin (Module.finrank ℝ M)
  let P : Set I := {i | 0 < w i}
  let N : Set I := {i | w i < 0}
  have hN : Pᶜ = N := by
    ext i
    change ¬ 0 < w i ↔ w i < 0
    rcases hw i with hi | hi <;> rw [hi] <;> norm_num
  let p : P ≃ Fin (sigPos Q) := Fintype.equivFinOfCardEq (by
    rw [sigPos_of_equiv_weightedSumSquares ⟨s⟩, Set.ncard_eq_toFinset_card',
      Set.toFinset_card])
  let n : (Pᶜ : Set I) ≃ Fin (sigNeg Q) := Fintype.equivFinOfCardEq (by
    rw [sigNeg_of_equiv_weightedSumSquares ⟨s⟩, ← show Pᶜ = {i | w i < 0} from hN,
      Set.ncard_eq_toFinset_card', Set.toFinset_card])
  let a : Fin (sigPos Q) ⊕ Fin (sigNeg Q) ≃ I :=
    (Equiv.sumCongr p.symm n.symm).trans (Equiv.Set.sumCompl P)
  let b := LinearEquiv.piCongrLeft' ℝ (fun _ : I ↦ ℝ) a.symm
  let c := LinearEquiv.sumPiEquivProdPi ℝ (Fin (sigPos Q)) (Fin (sigNeg Q)) (fun _ ↦ ℝ)
  let d := LinearEquiv.prodCongr
    (WithLp.linearEquiv 2 ℝ (Fin (sigPos Q) → ℝ)).symm
    (WithLp.linearEquiv 2 ℝ (Fin (sigNeg Q) → ℝ)).symm
  let e := (s.toLinearEquiv.trans (b.trans (c.trans d))).toContinuousLinearEquiv
  refine ⟨e, fun x ↦ ?_⟩
  have hp (i : Fin (sigPos Q)) : w (a (.inl i)) = 1 := by
    have hi : 0 < w (a (.inl i)) := (p.symm i).prop
    rcases hw (a (.inl i)) with hh | hh
    · rw [hh] at hi
      norm_num at hi
    · exact hh
  have hn (i : Fin (sigNeg Q)) : w (a (.inr i)) = -1 := by
    have hi : w (a (.inr i)) < 0 := by
      have hh : a (.inr i) ∈ Pᶜ := (n.symm i).prop
      rwa [hN] at hh
    rcases hw (a (.inr i)) with hh | hh
    · exact hh
    · rw [hh] at hi
      norm_num at hi
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  change Q x = (∑ i, (s x (a (.inl i))) ^ 2) - ∑ i, (s x (a (.inr i))) ^ 2
  rw [← s.map_app x]
  simp only [weightedSumSquares_apply, smul_eq_mul, ← pow_two]
  rw [← a.sum_comp (fun i ↦ w i * (s x i) ^ 2), Fintype.sum_sum_type]
  simp only [hp, hn, one_mul, neg_mul, ← Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Each even-dimensional Euclidean signed block is either zero or has
rank greater than one, including the extremal one-sided cases. -/
theorem evenBlockZeroOrLarge (n : ℕ) (hn : Even n) :
    (∀ x : EuclideanSpace ℝ (Fin n), x = 0) ∨
    1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
  by_cases h : n = 0
  · left
    haveI : Subsingleton (EuclideanSpace ℝ (Fin n)) :=
      Module.finrank_zero_iff.mp (finrank_euclideanSpace_fin.trans h)
    exact fun _ ↦ Subsingleton.elim _ _
  · right
    obtain ⟨k,hk⟩ := hn
    have ht : 1 < n := by omega
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast ht

end CannasHarness.Linear.Ch27SignedNormalBlocks
