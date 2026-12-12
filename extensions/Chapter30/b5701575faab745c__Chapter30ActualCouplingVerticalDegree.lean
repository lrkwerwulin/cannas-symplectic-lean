import CannasHarness.Chapter30ActualPositiveVectorPencilPolynomial

/-! Degree loss from genuine horizontal curvature and isotropic
vertical moment-coordinate slots: a nonzero pairing must place
all marked slots in distinct factors, which are constant. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5800000
noncomputable section
open Set Function
open scoped BigOperators
namespace CannasHarness.Smooth.Ch30BookCircle

variable {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V] {n : ℕ}

private theorem book_vertical_pair_image_mem (J : Finset (PairIndex n))
    (σ : Equiv.Perm (PairIndex n)) (j : Fin n) :
    j∈J.image (fun x => (σ.symm x).1) ↔
      σ (j,false)∈J ∨ σ (j,true)∈J := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x,hx,hj⟩
    have he : σ.symm x = (j,(σ.symm x).2) := Prod.ext hj rfl
    have h := congrArg σ he
    rw [σ.apply_symm_apply] at h
    cases hb : (σ.symm x).2 with
    | false => rw [hb] at h; exact Or.inl (h ▸ hx)
    | true => rw [hb] at h; exact Or.inr (h ▸ hx)
  · rintro (h|h)
    · exact ⟨σ (j,false),h,by simp⟩
    · exact ⟨σ (j,true),h,by simp⟩

private theorem book_vertical_pair_image_card (J : Finset (PairIndex n))
    (σ : Equiv.Perm (PairIndex n))
    (h : ¬∃ i : Fin n,σ (i,false)∈J ∧ σ (i,true)∈J) :
    (J.image (fun x => (σ.symm x).1)).card=J.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  have hx' : σ (σ.symm x)∈J := by rw [σ.apply_symm_apply]; exact Finset.mem_coe.mp hx
  have hy' : σ (σ.symm y)∈J := by rw [σ.apply_symm_apply]; exact Finset.mem_coe.mp hy
  let ix := (σ.symm x).1
  let iy := (σ.symm y).1
  let a := (σ.symm x).2
  let b := (σ.symm y).2
  change ix=iy at he
  have hix : σ (ix,a)∈J := hx'
  have hiy : σ (ix,b)∈J := he.symm ▸ hy'
  have hab : a=b := by
    cases ha : a <;> cases hb : b
    · rfl
    · exfalso
      exact h ⟨ix,ha ▸ hix,hb ▸ hiy⟩
    · exfalso
      exact h ⟨ix,hb ▸ hiy,ha ▸ hix⟩
    · rfl
  exact σ.symm.injective (Prod.ext he hab)

private theorem book_vertical_degree_count (T : Finset (Fin n)) :
    (∑ i : Fin n,if i∈T then (0:ℕ) else 1)=n-T.card := by
  have hF : ((Finset.univ : Finset (Fin n)).filter fun i => i∉T)=Finset.univ \ T := by
    ext i
    simp
  calc
    _ = ∑ _i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i∉T),(1:ℕ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases ht : i∈T <;> simp [ht]
    _ = n - T.card := by simp [hF,Finset.card_sdiff]

private theorem book_affine_entry_constant_of_vertical
    (B : LinearMap.BilinForm ℝ V) (C : I→LinearMap.BilinForm ℝ V)
    (u v : V) (h : ∀ i,C i u v=0) :
    bookVectorAffineBilinEntry B C u v=MvPolynomial.C (B u v) := by
  simp [bookVectorAffineBilinEntry,h]

/-- Degree at most n minus the number of marked vertical basis slots.
The lower dimension is not assumed; the vanishings hold directly
for the signed local coupling model on the raw moment product. -/
theorem book_positive_paired_vector_vertical_degree
    (B : LinearMap.BilinForm ℝ V) (C : I→LinearMap.BilinForm ℝ V)
    (b : PairIndex n→V) (J : Finset (PairIndex n))
    (hB : ∀ p∈J,∀ q∈J,B (b p) (b q)=0)
    (hC : ∀ i p q,p∈J ∨ q∈J → C i (b p) (b q)=0) :
    (bookPositivePairedVectorPolynomial B C b).totalDegree≤n-J.card := by
  have hProd : (bookPairedVectorAffinePolynomial B C b).totalDegree≤n-J.card := by
    unfold bookPairedVectorAffinePolynomial
    apply MvPolynomial.totalDegree_finsetSum_le
    intro σ _
    by_cases h : ∃ j : Fin n,σ (j,false)∈J ∧ σ (j,true)∈J
    · obtain ⟨j,h₁,h₂⟩ := h
      have hz : bookVectorAffineBilinEntry B C (b (σ (j,false))) (b (σ (j,true)))=0 := by
        rw [book_affine_entry_constant_of_vertical B C _ _ (fun i => hC i _ _ (Or.inl h₁)),hB _ h₁ _ h₂,
          map_zero]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hz,mul_zero,MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
    · let T := J.image fun x => (σ.symm x).1
      have hT : T.card=J.card := book_vertical_pair_image_card J σ h
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C,zero_add]
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      calc
        _ ≤ ∑ i : Fin n,if i∈T then (0:ℕ) else 1 := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : i∈T
          · rw [if_pos hi,book_affine_entry_constant_of_vertical B C _ _
               (fun k => hC k _ _ ((book_vertical_pair_image_mem J σ i).mp hi)),
                MvPolynomial.totalDegree_C]
          · rw [if_neg hi]
            exact book_vector_affine_bilin_entry_degree B C _ _
        _ = n-J.card := (book_vertical_degree_count T).trans (by rw [hT])
  have hN : (bookNormalizedPairedVectorPolynomial B C b).totalDegree≤n-J.card := by
    unfold bookNormalizedPairedVectorPolynomial
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C,zero_add]
    exact hProd
  dsimp only [bookPositivePairedVectorPolynomial]
  split <;> simpa using hN

#print axioms book_positive_paired_vector_vertical_degree
end CannasHarness.Smooth.Ch30BookCircle
