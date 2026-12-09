import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension

open QuadraticForm QuadraticMap

namespace CannasHarness.Chapter27SignatureEuclidean

theorem exists_signed_euclidean_coordinates {M : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    (Q : QuadraticForm ℝ M) (hQ : (associated (R := ℝ) Q).SeparatingLeft) :
    ∃ e : M ≃L[ℝ] (EuclideanSpace ℝ (Fin (sigPos Q)) × EuclideanSpace ℝ (Fin (sigNeg Q))),
      ∀ x, Q x = ‖(e x).1‖ ^ 2 - ‖(e x).2‖ ^ 2 := by
  classical
  obtain ⟨w, hw, he⟩ := Q.equivalent_one_neg_one_weighted_sum_squared hQ
  obtain ⟨L⟩ := he
  let f (i : Fin (Module.finrank ℝ M)) : Prop := 0 < w i
  let A := {i // f i}
  let B := {i // ¬ f i}
  have hn : {i | ¬ f i} = {i | w i < 0} := by
    ext i
    rcases hw i with hi | hi <;> norm_num [f,hi]
  have hpC : sigPos Q = Fintype.card A := by
    rw [sigPos_of_equiv_weightedSumSquares ⟨L⟩]
    change ({i | f i} : Set (Fin (Module.finrank ℝ M))).ncard = Fintype.card A
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact Fintype.card_congr (show ↥({i | f i} : Set (Fin (Module.finrank ℝ M))) ≃ A from Equiv.refl _)
  have hnC : sigNeg Q = Fintype.card B := by
    rw [sigNeg_of_equiv_weightedSumSquares ⟨L⟩, ← hn, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact Fintype.card_congr (show ↥({i | ¬ f i} : Set (Fin (Module.finrank ℝ M))) ≃ B from Equiv.refl _)
  let a : Fin (sigPos Q) ≃ A := (Equiv.cast (congrArg Fin hpC)).trans (Fintype.equivFin A).symm
  let b : Fin (sigNeg Q) ≃ B := (Equiv.cast (congrArg Fin hnC)).trans (Fintype.equivFin B).symm
  let c := (a.sumCongr b).trans (Equiv.sumCompl f)
  let e₀ := LinearEquiv.piCongrLeft' ℝ (fun _ : Fin (Module.finrank ℝ M) ↦ ℝ) c.symm
  let e₁ := LinearEquiv.sumArrowLequivProdArrow (Fin (sigPos Q)) (Fin (sigNeg Q)) ℝ ℝ
  let e₂ := (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin (sigPos Q))).symm.toLinearEquiv.prodCongr
    (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin (sigNeg Q))).symm.toLinearEquiv
  let E := L.toLinearEquiv.trans (e₀.trans (e₁.trans e₂))
  refine ⟨E.toContinuousLinearEquiv, ?_⟩
  intro x
  have hw₁ (i : Fin (sigPos Q)) : w (c (Sum.inl i)) = 1 := by
    have hi : 0 < w (c (Sum.inl i)) := (a i).property
    rcases hw (c (Sum.inl i)) with hh | hh
    · rw [hh] at hi
      norm_num at hi
    · exact hh
  have hw₂ (i : Fin (sigNeg Q)) : w (c (Sum.inr i)) = -1 := by
    have hi : ¬ 0 < w (c (Sum.inr i)) := (b i).property
    rcases hw (c (Sum.inr i)) with hh | hh
    · exact hh
    · rw [hh] at hi
      norm_num at hi
  have hh := L.map_app x
  rw [weightedSumSquares_apply] at hh
  rw [← hh, ← Equiv.sum_comp c, Fintype.sum_sum_type,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have hc : ((E.toContinuousLinearEquiv x).1) i = (L x) (c (Sum.inl i)) := by
      change (L x) (c.symm.symm (Sum.inl i)) = _
      rw [Equiv.symm_symm]
    rw [hw₁, hc]
    simp [pow_two]
  · apply Finset.sum_congr rfl
    intro i _
    have hc : ((E.toContinuousLinearEquiv x).2) i = (L x) (c (Sum.inr i)) := by
      change (L x) (c.symm.symm (Sum.inr i)) = _
      rw [Equiv.symm_symm]
    rw [hw₂, hc]
    simp [pow_two]

end CannasHarness.Chapter27SignatureEuclidean
