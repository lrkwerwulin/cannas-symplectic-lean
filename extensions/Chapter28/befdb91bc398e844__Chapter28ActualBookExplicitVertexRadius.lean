import CannasHarness.Chapter28ActualBookSignedEdgeSimplex

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9500000
noncomputable section

open Set Module
namespace CannasHarness.Chapter28ActualBookExplicitVertexRadius
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28IntegerPrimitiveDualNormals
open CannasHarness.Chapter28ActualBookCovectorEdgeDuality
open CannasHarness.Chapter28ActualBookSignedEdgeSimplex

variable {n : ℕ}
local notation "K" => Fin n
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "Z" => (K → ℤ)
local notation "m" => actualBookPrimitiveOutwardVector
local notation "e" => actualBookIntegralEdgeCovector
local notation "w" => actualBookEdgeSimplexWeight

/-- One explicit positive radius in the norm of the same ambient
book covectors. All normal sizes and edge lengths are the actual ones. -/
def actualBookVertexBallRadius (B : Basis K ℤ Z) (len : K → ℝ) : ℝ :=
  1 / (1 + ∑ i, ‖m B i‖ / len i)

private theorem coefficients_nonneg (B : Basis K ℤ Z) (len : K → ℝ)
    (hLen : ∀ i, 0 < len i) (q x : V) (i : K)
    (h : x (m B i) ≤ q (m B i)) : 0 ≤ w B len q x i := by
  change 0 ≤ -(x (m B i) - q (m B i)) / len i
  exact div_nonneg (neg_nonneg.mpr (sub_nonpos.mpr h)) (hLen i).le

theorem actualBookVertexBallRadius_pos (B : Basis K ℤ Z) (len : K → ℝ)
    (hLen : ∀ i, 0 < len i) : 0 < actualBookVertexBallRadius B len := by
  have h : 0 ≤ ∑ i, ‖m B i‖ / len i :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (norm_nonneg _) (hLen i).le
  exact div_pos one_pos (by linarith)

theorem actualBookBall_weights_sum_lt_one (B : Basis K ℤ Z) (len : K → ℝ)
    (hLen : ∀ i, 0 < len i) (q x : V)
    (hx : x ∈ Metric.ball q (actualBookVertexBallRadius B len)) :
    (∑ i, w B len q x i) < 1 := by
  let T := ∑ i, ‖m B i‖ / len i
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ ↦ div_nonneg (norm_nonneg _) (hLen i).le
  have hD : 0 < 1 + T := by linarith
  have hr : ‖x-q‖ < 1/(1+T) := by
    rw [Metric.mem_ball,dist_eq_norm] at hx
    exact hx
  have hMul : ‖x-q‖ * (1+T) < 1 := (lt_div_iff₀ hD).mp hr
  have hBound : (∑ i, w B len q x i) ≤ ‖x-q‖ * T := by
    change (∑ i, w B len q x i) ≤ ‖x-q‖ * ∑ i, ‖m B i‖ / len i
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hAbs : -(x-q) (m B i) ≤ ‖(x-q) (m B i)‖ := by
      rw [Real.norm_eq_abs]
      exact neg_le_abs _
    calc
      w B len q x i ≤ (‖x-q‖ * ‖m B i‖) / len i :=
        div_le_div_of_nonneg_right (hAbs.trans ((x-q).le_opNorm (m B i))) (hLen i).le
      _ = ‖x-q‖ * (‖m B i‖ / len i) := by rw [mul_div_assoc]
  apply hBound.trans_lt
  calc
    ‖x-q‖ * T ≤ ‖x-q‖ * (1+T) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg (x-q))
    _ < 1 := hMul

/-- Actual equality in one metric ball, with the globally supporting
inequalities identified by the same original outward integral basis.
The only geometric inputs are convexity, actual edge endpoints and
actual support, not a local germ or radius. -/
theorem actualBookVertexBall_of_edges_and_support {bookQ : Set V}
    (hQ : Convex ℝ bookQ) (B : Basis K ℤ Z) (len : K → ℝ)
    (hLen : ∀ i, 0 < len i) (q : V) (hq : q ∈ bookQ)
    (hEnd : ∀ i, q + len i • e B i ∈ bookQ)
    (hSupport : ∀ x ∈ bookQ, ∀ i, x (m B i) ≤ q (m B i)) :
    0 < actualBookVertexBallRadius B len ∧
      ∀ x ∈ Metric.ball q (actualBookVertexBallRadius B len),
        x ∈ bookQ ↔ ∀ i, x (m B i) ≤ q (m B i) := by
  refine ⟨actualBookVertexBallRadius_pos B len hLen,?_⟩
  intro x hx
  refine ⟨hSupport x,fun h ↦ actualBookEdgeSimplex_mem hQ B len hLen q x hq hEnd ?_
    (actualBookBall_weights_sum_lt_one B len hLen q x hx).le⟩
  exact fun i ↦ coefficients_nonneg B len hLen q x i (h i)

#print axioms actualBookVertexBallRadius_pos
#print axioms actualBookBall_weights_sum_lt_one
#print axioms actualBookVertexBall_of_edges_and_support
end CannasHarness.Chapter28ActualBookExplicitVertexRadius
