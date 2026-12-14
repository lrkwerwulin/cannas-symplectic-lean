import CannasHarness.Chapter28ActualBookSignedRadialBallMark

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11000000
noncomputable section

open Set Module
namespace RawActualBookRadialBallGerms
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28IntegerPrimitiveDualNormals
open CannasHarness.Chapter28ActualBookCovectorEdgeDuality
open CannasHarness.Chapter28ActualBookSignedEdgeSimplex
open CannasHarness.Chapter28ActualBookExplicitVertexRadius

local notation "m" => actualBookPrimitiveOutwardVector
local notation "e" => actualBookIntegralEdgeCovector
local notation "r" => actualBookVertexBallRadius
local notation "K" => Fin 2
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "Z" => (K → ℤ)

private def center : V :=
  ContinuousLinearMap.proj (0 : K) + (2:ℝ) • (ContinuousLinearMap.proj (1 : K) : V)

private def len (i : K) : ℝ := if i=0 then 2 else 1
private theorem len_pos (i : K) : 0 < len i := by
  by_cases h : i=0 <;> simp [len,h]

private def actualTriangle (B : Basis K ℤ Z) : Set V :=
  convexHull ℝ (insert center (range (fun i : K ↦ center+len i • e B i)))

/-- Literal finite triangle with unequal edge lengths, translated in
the actual book covectors. Contains its actual two endpoints; no
support, germ, radius, or shape predicate is a premise of this test. -/
theorem raw_literal_rank_two_translated_triangle_ball (B : Basis K ℤ Z) :
    0 < r B len ∧ ∀ x ∈ Metric.ball center (r B len),
      x ∈ actualTriangle B ↔ ∀ i, x (m B i) ≤ center (m B i) := by
  apply actualBookVertexBall_of_edges_and_support (convex_convexHull ℝ _) B len len_pos center
  · exact subset_convexHull ℝ _ (mem_insert _ _)
  · intro i
    exact subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_range_self i))
  · intro x hx i
    let H : Set V := {y | y (m B i) ≤ center (m B i)}
    have hc : Convex ℝ H := (convex_Iic _).linear_preimage
      (ContinuousLinearMap.apply ℝ ℝ (m B i)).toLinearMap
    have hs : insert center (range (fun j : K ↦ center+len j • e B j)) ⊆ H := by
      intro y hy
      rcases mem_insert_iff.mp hy with (rfl | hy)
      · change center (m B i) ≤ center (m B i)
        exact le_rfl
      obtain ⟨j,rfl⟩ := hy
      change center (m B i) + len j * e B j (m B i) ≤ center (m B i)
      have he : e B j (m B i) = -(if j=i then (1:ℝ) else 0) :=
        actualBookIntegralEdge_outward_pairing B j i
      rw [he]
      by_cases hj : j=i
      · rw [if_pos hj]
        linarith [len_pos j]
      · rw [if_neg hj,neg_zero,mul_zero,add_zero]
    exact convexHull_min hs hc hx

/-- In rank zero the radius is exactly one and all statements are
about the actual singleton, not fictitious incident edges. -/
theorem raw_literal_book_zero_rank_singleton
    (B : Basis (Fin 0) ℤ (Fin 0 → ℤ)) (q : (Fin 0 → ℝ) →L[ℝ] ℝ) :
    r B (fun _ ↦ 1) = 1 ∧ ∀ x ∈ Metric.ball q 1,
      x ∈ ({q} : Set ((Fin 0 → ℝ) →L[ℝ] ℝ)) ↔ ∀ i : Fin 0, x (m B i) ≤ q (m B i) := by
  have hk : r B (fun _ ↦ 1) = 1 := by simp [actualBookVertexBallRadius]
  have h := actualBookVertexBall_of_edges_and_support
    (bookQ := {q}) (convex_singleton q) B (fun _ ↦ 1) (fun i ↦ i.elim0) q
    (mem_singleton q) (fun i ↦ i.elim0) (fun _ _ i ↦ i.elim0)
  rw [hk] at h
  exact ⟨hk,h.2⟩

#print axioms raw_literal_rank_two_translated_triangle_ball
#print axioms raw_literal_book_zero_rank_singleton
end RawActualBookRadialBallGerms
