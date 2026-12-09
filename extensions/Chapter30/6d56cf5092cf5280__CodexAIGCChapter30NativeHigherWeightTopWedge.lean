import CannasHarness.CodexAIGCChapter30NativeHigherWeightWordExpansion
import Mathlib.GroupTheory.Perm.Sign

/-! The actual highest curvature wedge: repeated block words vanish,
the surviving pair permutations have positive sign, and the finite
permutation count gives the factorial. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4600000

noncomputable section
open scoped BigOperators
open Set Module
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal

namespace CannasHarness.Smooth.NativeHigherWeight

variable {n : ℕ}

theorem wordTensor_zero_of_repeated {k : ℕ} {f : Fin k → Fin n}
    {i j : Fin k} (hne : i ≠ j) (h : f i = f j) :
    wordTensor k f = 0 := by
  ext v
  unfold wordTensor
  rw [covectorVolume_apply_det]
  let a := pairIndex k (i,0)
  let b := pairIndex k (j,0)
  have hab : a ≠ b := fun e => hne (congrArg Prod.fst ((pairIndex k).injective e))
  have hrow : (fun t => wordCovectors k f a (v t)) =
      fun t => wordCovectors k f b (v t) := by
    funext t
    change wordCovectors k f (pairIndex k (i,0)) (v t) =
      wordCovectors k f (pairIndex k (j,0)) (v t)
    rw [wordCovectors_pair,wordCovectors_pair,h]
  have hz := Matrix.det_zero_of_row_eq
    (M := (fun p q => wordCovectors k f p (v q) : Matrix (Fin (2*k)) (Fin (2*k)) ℝ)) hab hrow
  exact hz

theorem wordTensor_top_eq_of_perm (π : Equiv.Perm (Fin n)) :
    wordTensor n (fun i => π i) = wordTensor n (id : Fin n → Fin n) := by
  classical
  ext v
  unfold wordTensor
  rw [covectorVolume_apply_det,covectorVolume_apply_det]
  let τ : Equiv.Perm (Fin n × Fin 2) := Equiv.prodCongrLeft (fun _ : Fin 2 => π)
  let σ : Equiv.Perm (Fin (2*n)) := (pairIndex n).permCongr τ
  have hs : Equiv.Perm.sign σ = 1 := by
    rw [show σ = (pairIndex n).permCongr τ from rfl,Equiv.Perm.sign_permCongr]
    rw [show τ = Equiv.prodCongrLeft (fun _ : Fin 2 => π) from rfl,
      Equiv.Perm.sign_prodCongrLeft, Fin.prod_univ_two, ← pow_two,Int.units_sq]
  let B : Matrix (Fin (2*n)) (Fin (2*n)) ℝ :=
    fun i j => wordCovectors n id i (v j)
  have hB : (fun i j => wordCovectors n (fun l => π l) i (v j)) =
      B.submatrix σ id := by
    ext i j
    have hi := (pairIndex n).apply_symm_apply i
    rcases hp : (pairIndex n).symm i with ⟨r,s⟩
    rw [hp] at hi
    subst i
    have hσ : σ (pairIndex n (r,s)) = pairIndex n (π r,s) := by
      simp [σ,τ,Equiv.prodCongrLeft]
    change wordCovectors n (fun l => π l) (pairIndex n (r,s)) (v j) =
      wordCovectors n id (σ (pairIndex n (r,s))) (v j)
    rw [hσ,wordCovectors_pair,wordCovectors_pair]
    rfl
  rw [hB, Matrix.det_permute,hs]
  simp [B]

theorem wordCoeff_top_eq_of_perm (w : Fin n → ℤ) (π : Equiv.Perm (Fin n)) :
    wordCoeff w n (fun i => π i) = 2^n / ∏ i, (w i : ℝ) := by
  unfold wordCoeff
  rw [show (∏ j, 2 / (w (π j):ℝ)) = ∏ j, 2/(w j:ℝ) from
    Equiv.prod_comp π (fun j => 2/(w j:ℝ)),Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- Signed exact coefficient of the true top wedge on the true ordered
volume form. This holds in every dimension, without numerical integration. -/
theorem sigma_curvature_topPower (w : Fin n → ℤ) (z : Model n) :
    (show NativeAlt (Model n) (2*n) from formPower (sigma w).exteriorDerivative n z) =
      (2^n*(Nat.factorial n:ℝ)/(∏ i, (w i : ℝ))) •
        wordTensor n (id : Fin n → Fin n) := by
  classical
  rw [sigma_curvature_formPower_words]
  let F (f : Fin n → Fin n) := wordCoeff w n f • wordTensor n f
  let C : NativeAlt (Model n) (2*n) :=
    (2^n/(∏ i, (w i:ℝ))) • wordTensor n (id : Fin n → Fin n)
  have h (f : Fin n → Fin n) : F f = if Function.Injective f then C else 0 := by
    by_cases hf : Function.Injective f
    · rw [if_pos hf]
      let e := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf)
      have hE : f = (fun i => e i) := rfl
      unfold F C
      rw [hE,wordCoeff_top_eq_of_perm,wordTensor_top_eq_of_perm]
    · rw [if_neg hf]
      have hh : ∃ i j : Fin n, f i = f j ∧ i ≠ j := by
        by_contra h'
        apply hf
        intro i j hij
        by_contra hne
        exact h' ⟨i,j,hij,hne⟩
      obtain ⟨i,j,hij,hne⟩ := hh
      unfold F
      rw [wordTensor_zero_of_repeated hne hij,smul_zero]
  change (∑ f, F f) = _
  simp_rw [h]
  let S := {f : Fin n → Fin n // Function.Injective f}
  let e : Equiv.Perm (Fin n) ≃ S :=
    { toFun := fun p => ⟨p,p.injective⟩
      invFun := fun f => Equiv.ofBijective f.val ((Finite.injective_iff_bijective).mp f.property)
      left_inv := fun p => Equiv.ext fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl }
  have hN : Fintype.card S = Nat.factorial n := by rw [← Fintype.card_congr e,Fintype.card_perm,Fintype.card_fin]
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]
  change (∑ _ : S, C) = _
  rw [Finset.sum_const,Finset.card_univ,hN]
  unfold C
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  congr 1
  ring

def orderedPairBasis (n : ℕ) : Basis (Fin (2*n)) ℝ (Model n) :=
  (EuclideanSpace.basisFun (Fin n × Fin 2) ℝ).toBasis.reindex (pairIndex n)

theorem wordTensor_id_apply_det (n : ℕ) (v : Fin (2*n) → Model n) :
    wordTensor n (id : Fin n → Fin n) v = (orderedPairBasis n).det v := by
  rw [wordTensor,covectorVolume_apply_det,Basis.det_apply]
  congr 1
  ext i j
  have h := (pairIndex n).apply_symm_apply i
  rcases he : (pairIndex n).symm i with ⟨r,s⟩
  rw [he] at h
  subst i
  change wordCovectors n id (pairIndex n (r,s)) (v j) =
    (orderedPairBasis n).repr (v j) (pairIndex n (r,s))
  rw [wordCovectors_pair,orderedPairBasis,Basis.repr_reindex_apply,Equiv.symm_apply_apply]
  rfl

end CannasHarness.Smooth.NativeHigherWeight
