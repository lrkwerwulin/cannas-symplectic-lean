import CannasHarness.Chapter30ActualReferenceTopTensorExpansion
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! True derivative in the normed space of continuous alternating tensors,
not just derivatives of a selected scalar evaluation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 310000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function
open scoped ContDiff Manifold BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ] ℝ)
local notation "TopA" => (E [⋀^BookTopPairSlots n]→L[ℝ] ℝ)

private def topVariationWeight (s : ℝ) (j : Bool) : ℝ := if j then s else 1
private def topVariationSlope (j : Bool) : ℝ := if j then 1 else 0
private def topVariationFactor (A B : A₂) (j : Bool) : A₂ := if j then B else A
private def topVariationSingleton (i : Fin n) (j : Fin n) : Bool := decide (j = i)

private theorem top_variation_weight_hasDerivAt (b : Bool) :
    HasDerivAt (fun s : ℝ => topVariationWeight s b) (topVariationSlope b) 0 := by
  cases b
  · change HasDerivAt (fun _ : ℝ => (1:ℝ)) 0 (0:ℝ)
    exact hasDerivAt_one (0:ℝ)
  · exact hasDerivAt_id' (0:ℝ)

private theorem top_variation_singleton_weight (f : Fin n → Bool) (i : Fin n) :
    (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, topVariationWeight 0 (f j)) *
      topVariationSlope (f i) = if f = topVariationSingleton i then 1 else 0 := by
  classical
  by_cases h : f = topVariationSingleton i
  · subst f
    have hp : (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
      topVariationWeight 0 (topVariationSingleton i j)) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      have hji := (Finset.mem_erase.mp hj).1
      simp [topVariationWeight,topVariationSingleton,hji]
    rw [hp]
    simp [topVariationSlope,topVariationSingleton]
  · rw [if_neg h]
    by_cases hi : f i = true
    · have hEx : ∃ j : Fin n, j ≠ i ∧ f j = true := by
        by_contra! hn
        apply h
        funext j
        by_cases hj : j = i
        · subst j
          simpa [topVariationSingleton] using hi
        · have hF : f j = false := Bool.eq_false_of_not_eq_true (hn j hj)
          simpa [topVariationSingleton,hj] using hF
      obtain ⟨j,hj,hjt⟩ := hEx
      have h0 : (∏ k ∈ (Finset.univ : Finset (Fin n)).erase i,
        topVariationWeight 0 (f k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩)
          (by simp [topVariationWeight,hjt])
      rw [h0,zero_mul]
    · simp [topVariationSlope,hi]

/-- The literal one-factor replacements in the fixed ordered pair slots.
The original normalization is inside every mixed tensor. -/
def bookActualTopLineVariation (A B : A₂) : TopA :=
  ∑ i : Fin n, bookActualMixedNormalizedTopExterior (fun j => if j=i then B else A)

/-- The exact affine-line derivative of the normalized alternating tensor.
The product rule retains exactly those assignments with one varied factor. -/
theorem book_actual_normalized_top_line_hasDerivAt (A B : A₂) :
    HasDerivAt (fun s : ℝ =>
      bookActualMixedNormalizedTopExterior (fun _ : Fin n => A + s • B))
      (bookActualTopLineVariation (n:=n) A B) 0 := by
  classical
  let T (f : Fin n → Bool) : TopA :=
    bookActualMixedNormalizedTopExterior (fun i => topVariationFactor A B (f i))
  let W (f : Fin n → Bool) (s : ℝ) := ∏ i, topVariationWeight s (f i)
  let dW (f : Fin n → Bool) := ∑ i, (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
    topVariationWeight 0 (f j)) * topVariationSlope (f i)
  have hT (f : Fin n → Bool) : HasDerivAt (W f) (dW f) 0 := by
    simpa only [W,dW,smul_eq_mul] using
      (HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i : Fin n => fun s : ℝ =>
        topVariationWeight s (f i)) (f' := fun i => topVariationSlope (f i))
        (fun i _ => top_variation_weight_hasDerivAt (f i)))
  have hSum : HasDerivAt (fun s : ℝ => ∑ f, W f s • T f) (∑ f, dW f • T f) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) (A := fun f : Fin n → Bool => fun s : ℝ => W f s • T f)
      (A' := fun f => dW f • T f) (fun f _ => (hT f).smul_const (T f))
  have hFn : (fun s : ℝ => bookActualMixedNormalizedTopExterior (fun _ : Fin n => A + s • B)) =
      fun s : ℝ => ∑ f, W f s • T f := by
    funext s
    have hAB : A + s • B = ∑ j : Bool, topVariationWeight s j • topVariationFactor A B j := by
      rw [Fintype.sum_bool]
      simp [topVariationWeight,topVariationFactor,add_comm]
    rw [hAB]
    exact book_actual_mixed_normalized_top_sum_expansion
      (topVariationFactor A B) (topVariationWeight s)
  have hDiff : (∑ f : Fin n → Bool, dW f • T f) = bookActualTopLineVariation (n:=n) A B := by
    calc
      _ = ∑ f : Fin n → Bool, ∑ i : Fin n,
          (if f = topVariationSingleton i then (1:ℝ) else 0) • T f := by
        simp only [dW,Finset.sum_smul,top_variation_singleton_weight]
      _ = ∑ i : Fin n, T (topVariationSingleton i) := by
        rw [Finset.sum_comm]
        simp only [ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      _ = _ := by
        unfold bookActualTopLineVariation
        apply Finset.sum_congr rfl
        intro i _
        change bookActualMixedNormalizedTopExterior (fun j => topVariationFactor A B
          (topVariationSingleton i j)) = bookActualMixedNormalizedTopExterior _
        apply congrArg bookActualMixedNormalizedTopExterior
        funext j
        by_cases h : j = i <;> simp [topVariationFactor,topVariationSingleton,h]
  rw [hFn,← hDiff]
  exact hSum

end Cannas.ActualBookNearbyFree
