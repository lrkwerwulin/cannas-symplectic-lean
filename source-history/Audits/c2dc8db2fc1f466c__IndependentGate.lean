import CannasHarness.Chapter27ActualOriginalEffectiveFixedPointCount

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

/-- Literal printed corollary, no supplied vertex, regularity, or
separate dimension witness. -/
theorem literal_27_2_native_fixed_count (I : Type u) [Fintype I] :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ →
      (∀ g : I → Circle, (∀ p : M, ψ.action g p=p) → g=1) →
      Nonempty (Fin (Module.finrank ℝ (CircleProductModel I)+1) ↪
        {p : M | ∀ g : I → Circle, ψ.action g p=p}) :=
  actual_original_cannas_corollary_27_2 I

/-- Actual rank two yields three distinct original fixed points with
three distinct original moment covectors. -/
theorem actual_effective_two_torus_three_fixed_covectors :
    letI := standardCircleProductChartedSpace (Fin 2)
    ∀ (ψ : SmoothAction (CircleProductModel (Fin 2)) (Fin 2 → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel (Fin 2) →L[ℝ] ℝ),
      IsMomentMap ψ w μ →
      (∀ g : Fin 2 → Circle, (∀ p : M, ψ.action g p=p) → g=1) →
      ∃ j : Fin 3 ↪ {p : M | ∀ g : Fin 2 → Circle, ψ.action g p=p},
        Injective (fun i => μ (j i : M)) := by
  letI := standardCircleProductChartedSpace (Fin 2)
  intro ψ w μ hμ hEff
  have h := actual_original_27_2_distinct_fixed_moment_values (Fin 2) ψ w μ hμ hEff
  have hD : Module.finrank ℝ (CircleProductModel (Fin 2))=2 := by
    simp [CircleProductModel,Module.finrank_pi_fintype]
  rw [hD] at h
  exact h

omit [CompactSpace M] in
/-- Native full-rank original source under genuine effectivity,
even without compactness in this supporting conclusion. -/
theorem actual_effective_native_regular_source (I : Type u) [Fintype I] :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ →
      (∀ g : I → Circle, (∀ p : M, ψ.action g p=p) → g=1) →
      ∃ p : M, Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel I →L[ℝ] ℝ) μ p) :=
  actual_effective_native_torus_has_full_rank_source

#print axioms literal_27_2_native_fixed_count
#print axioms actual_effective_two_torus_three_fixed_covectors
#print axioms actual_effective_native_regular_source
end CannasHarness.Smooth.Ch27HigherRank.Raw
