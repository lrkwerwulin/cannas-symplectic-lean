import CannasHarness.Chapter28ActualOriginalUnmarkedPrimitiveLocalMaximum

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace RawActualOriginalUnmarkedPrimitiveLocalMaximum
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualIntegerPhaseFiniteFibers
open CannasHarness.Chapter28ActualUnmarkedPrimitiveBochner
open CannasHarness.Chapter28ActualOriginalUnmarkedPrimitiveLocalMaximum

variable {N E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [PreconnectedSpace M]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance originalLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

theorem raw_original_primitive_moments_have_true_local_maxima
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω)
    (hEff : ∀ g : G, (∀ q : M, ψ.action g q = q) → g = 1)
    (hToric : finrank ℝ E = 2 * Fintype.card N) :
    ∃ (K : Type) (hK : Fintype K),
      letI : Fintype K := hK
      ∃ a : K → N → ℤ,
        range (actualIntegerArrayMonomial a) = (ψ.stabilizer p : Set G) ∧
        ∀ k : K, IsLocalMax (fun q : M ↦ μ q (actualUnmarkedPrimitiveAmbientVelocity a k)) p := by
  obtain ⟨_S,_P,K,hK,a,_b,_e,-,-,-,-,hRng,-,hMax⟩ :=
    exists_actualOriginalUnmarkedPrimitiveMomentLocalMaxima ψ p Ω μ hμ hω hEff hToric
  letI : Fintype K := hK
  refine ⟨K,hK,a,hRng,fun k ↦ ?_⟩
  obtain ⟨-,-,-,-,-,-,-,-,hM,-⟩ := hMax k
  exact hM

theorem raw_original_unmarked_common_chart_has_actual_equality_planes
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω)
    (hEff : ∀ g : G, (∀ q : M, ψ.action g q = q) → g = 1)
    (hToric : finrank ℝ E = 2 * Fintype.card N) :
    ∃ (K : Type) (hK : Fintype K),
      letI : Fintype K := hK
      ∃ (a : K → N → ℤ) (e : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M E ∞),
        p ∈ e.source ∧ e p = 0 ∧
        ∀ k : K,
          ∃ (c : E →L[ℝ] ℂ) (A : ℂ →L[ℝ] E) (V : Set M),
            (∀ z : ℂ, c (A z) = z) ∧ IsOpen V ∧ p ∈ V ∧ V ⊆ e.source ∧
            ∀ q ∈ V, μ q (actualUnmarkedPrimitiveAmbientVelocity a k) =
              μ p (actualUnmarkedPrimitiveAmbientVelocity a k) ↔ c (e q) = 0 := by
  obtain ⟨_S,_P,K,hK,a,_b,e,hpE,he0,-,-,-,-,hMax⟩ :=
    exists_actualOriginalUnmarkedPrimitiveMomentLocalMaxima ψ p Ω μ hμ hω hEff hToric
  letI : Fintype K := hK
  refine ⟨K,hK,a,e,hpE,he0,fun k ↦ ?_⟩
  obtain ⟨c,A,V,-,hCA,hV,hpV,hVS,-,hEq⟩ := hMax k
  exact ⟨c,A,V,hCA,hV,hpV,hVS,hEq⟩

#print axioms raw_original_primitive_moments_have_true_local_maxima
#print axioms raw_original_unmarked_common_chart_has_actual_equality_planes
end RawActualOriginalUnmarkedPrimitiveLocalMaximum
