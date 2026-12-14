import CannasHarness.Chapter30ActualReferenceContinuousTopExterior
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees

/-! A polynomial expansion with actual mixed continuous alternating
coefficients, not a determinant-square or absolute-density formula.
The scalar polynomial is its signed evaluation in a fixed order. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1950000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function
open scoped ContDiff Manifold BigOperators

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ}
local notation "Slots" => (BookTopPairSlots n)
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ] ℝ)

/-- Multilinear expansion in the actual alternating coefficients.
Each term selects one original coefficient at each literal pair. -/
theorem book_actual_mixed_normalized_top_sum_expansion [Fintype J]
    (B : J → A₂) (r : J → ℝ) :
    bookActualMixedNormalizedTopExterior (fun _ : Fin n => ∑ j, r j • B j) =
      ∑ f : Fin n → J, (∏ i, r (f i)) • bookActualMixedNormalizedTopExterior (fun i => B (f i)) := by
  classical
  apply ContinuousAlternatingMap.ext
  intro v
  let ψ (σ : Equiv.Perm Slots) (f : Fin n → J) :=
    ∏ i, B (f i) (fun j => v (σ (i,j)))
  let R (f : Fin n → J) := ∏ i, r (f i)
  have hProd (σ : Equiv.Perm Slots) :
      (∏ i : Fin n, ∑ j : J, r j * B j (fun k => v (σ (i,k)))) = ∑ f, R f * ψ σ f := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro f _
    exact Finset.prod_mul_distrib
  simp only [ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul,
    book_actual_mixed_normalized_top_exterior_apply]
  calc
    _ = ∑ σ : Equiv.Perm Slots, ∑ f : Fin n → J,
        bookTopNormalizingFactor n * (bookTopPermutationWeight σ * (R f * ψ σ f)) := by
      simp_rw [hProd,Finset.mul_sum]
    _ = ∑ f : Fin n → J, ∑ σ : Equiv.Perm Slots,
        bookTopNormalizingFactor n * (bookTopPermutationWeight σ * (R f * ψ σ f)) :=
      Finset.sum_comm
    _ = _ := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      apply Finset.sum_congr rfl
      intro σ _
      dsimp [R,ψ]
      ring

/-- The normalized signed weights, with the affine constant
label retained even for an empty marking. -/
def bookTopClockWeight (x : J → ℝ) : Option J → ℝ
  | none => 1
  | some j => -x j

def bookTopClockWeightPolynomial : Option J → MvPolynomial J ℝ
  | none => 1
  | some j => -MvPolynomial.X j

theorem book_top_clock_weight_eval (x : J → ℝ) (j : Option J) :
    MvPolynomial.eval x (bookTopClockWeightPolynomial j) = bookTopClockWeight x j := by
  cases j <;> simp [bookTopClockWeightPolynomial,bookTopClockWeight]

theorem book_top_clock_weight_degree (j : Option J) :
    (bookTopClockWeightPolynomial j).totalDegree ≤ 1 := by
  cases j <;> simp [bookTopClockWeightPolynomial]

/-- Evaluate actual mixed alternating tensor coefficients in one
fixed ordered frame; the output is the signed scalar polynomial. -/
def bookActualSignedTopFramePolynomial [Fintype J] (B : Option J → A₂)
    (v : Slots → E) : MvPolynomial J ℝ :=
  ∑ f : Fin n → Option J,
    MvPolynomial.C (bookActualMixedNormalizedTopExterior (fun i => B (f i)) v) *
      ∏ i, bookTopClockWeightPolynomial (f i)

theorem book_actual_signed_top_frame_polynomial_degree [Fintype J]
    (B : Option J → A₂) (v : Slots → E) :
    (bookActualSignedTopFramePolynomial B v).totalDegree ≤ n := by
  unfold bookActualSignedTopFramePolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro f _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C,zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n,(1:ℕ) :=
      Finset.sum_le_sum (fun i _ => book_top_clock_weight_degree (f i))
    _ = n := by simp

theorem book_actual_signed_top_frame_polynomial_eval [Fintype J]
    (B : Option J → A₂) (v : Slots → E) (x : J → ℝ) :
    MvPolynomial.eval x (bookActualSignedTopFramePolynomial B v) =
      bookActualMixedNormalizedTopExterior (fun _ : Fin n => ∑ j, bookTopClockWeight x j • B j) v := by
  rw [book_actual_mixed_normalized_top_sum_expansion]
  simp only [bookActualSignedTopFramePolynomial,map_sum,map_mul,map_prod,MvPolynomial.eval_C,
    book_top_clock_weight_eval,ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro f _
  exact mul_comm _ _

end Cannas.ActualBookNearbyFree
