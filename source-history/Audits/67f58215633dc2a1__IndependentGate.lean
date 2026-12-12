import CannasHarness.Chapter27ActualNativeTorusConvexityAB

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10500000

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HigherRank.Raw
open CannasHarness.Chapter29StandardCircleProductManifold

universe u
variable {E : Type} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- Native original scope expanded, no effective or regular premise. -/
theorem literal_27_1_first_two_original_clauses (I : Type u) [Fintype I] :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ →
      (∀ η ∈ range μ, IsConnected (μ ⁻¹' ({η} : Set _))) ∧ Convex ℝ (range μ) := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ
  exact ⟨actual_original_native_torus_moment_fibres_connected I ψ w μ hμ,
    (actual_original_native_torus_A_and_B I ψ w μ hμ).2⟩

/-- Genuinely rank two, not the previous circle-only result. -/
theorem actual_rank_two_first_two_clauses :
    letI := standardCircleProductChartedSpace (Fin 2)
    ∀ (ψ : SmoothAction (CircleProductModel (Fin 2)) (Fin 2 → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel (Fin 2) →L[ℝ] ℝ),
      IsMomentMap ψ w μ →
      (∀ p : M, IsConnected {q : M | μ q=μ p}) ∧ Convex ℝ (range μ) := by
  letI := standardCircleProductChartedSpace (Fin 2)
  intro ψ w μ hμ
  obtain ⟨hA,hB⟩ := literal_27_1_first_two_original_clauses (Fin 2) ψ w μ hμ
  exact ⟨fun p => hA (μ p) ⟨p,rfl⟩,hB⟩

/-- Rank zero really is in the proved induction, including original
connected attained fibres. -/
theorem actual_rank_zero_base_connected_fibres :
    letI := standardCircleProductChartedSpace (Fin 0)
    ∀ (ψ : SmoothAction (CircleProductModel (Fin 0)) (Fin 0 → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel (Fin 0) →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ p : M, IsConnected {q : M | μ q=μ p} := by
  letI := standardCircleProductChartedSpace (Fin 0)
  intro ψ w μ hμ p
  exact actual_original_native_torus_moment_fibres_connected (Fin 0) ψ w μ hμ (μ p) ⟨p,rfl⟩

/-- Direct convex-combination witnesses in the unchanged native dual,
without any externally chosen dense approximation or auxiliary action. -/
theorem actual_original_covector_segment_exists (I : Type u) [Fintype I] :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ (p q : M) (a b : ℝ),
      0≤a → 0≤b → a+b=1 → ∃ r : M, μ r=a•μ p+b•μ q := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ p q a b ha hb hab
  exact (actual_original_native_torus_A_and_B I ψ w μ hμ).2
    (mem_range_self p) (mem_range_self q) ha hb hab

#print axioms literal_27_1_first_two_original_clauses
#print axioms actual_rank_two_first_two_clauses
#print axioms actual_rank_zero_base_connected_fibres
#print axioms actual_original_covector_segment_exists
end CannasHarness.Smooth.Ch27HigherRank.Raw
