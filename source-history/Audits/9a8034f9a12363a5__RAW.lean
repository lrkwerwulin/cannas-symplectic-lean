import CannasHarness.Chapter24ActualDirectOrbitAtlas

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualDirectOrbitAtlasRaw
open Ch24ActualDirectZeroLevel Ch24ActualDirectZeroLevelAction Ch24ActualDirectOrbitAtlas
open Ch22OrbitStabilizer

variable {D E G M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (hFree : ∀ x : M, μ x = 0 → ∀ g : G, ψ.action g x = x → g = 1)

theorem literalDirectOrbitAtlas :
    let Z := {x : M // μ x = 0}
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ (D →L[ℝ] ℝ)))
    letI : ChartedSpace F Z := actualDirectZeroLevelAtlas ψ w μ hm hFree
    let a := actualDirectZeroLevelSmoothAction ψ w μ hm hFree
    letI : MulAction G Z := asMulAction a
    let Q := Quotient (MulAction.orbitRel G Z)
    let q : Z → Q := Quotient.mk (MulAction.orbitRel G Z)
    let S := EuclideanSpace ℝ (Fin (Module.finrank ℝ F - Module.finrank ℝ D))
    letI : ChartedSpace S Q := actualDirectOrbitChartedSpace ψ w μ hm hFree
    let U := actualDirectOrbitSectionDomain ψ w μ hm hFree
    IsManifold 𝓘(ℝ,S) ∞ Q ∧ IsOpenQuotientMap q ∧ ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,S) ∞ q ∧
      (∀ p : Z, ∃ (y : U p) (s : U p → Z), y.val = q p ∧ s y = p ∧
        (∀ z : U p, q (s z) = z.val) ∧ ContMDiff 𝓘(ℝ,S) 𝓘(ℝ,F) ∞ s) ∧
      ∀ p : Z, Surjective (show F →L[ℝ] S from mfderiv 𝓘(ℝ,F) 𝓘(ℝ,S) q p) :=
  ⟨actualDirectOrbitIsManifold ψ w μ hm hFree,actual_directOrbitProjection_openQuotient ψ w μ hm hFree,
    actual_directOrbitProjection_smooth ψ w μ hm hFree,
    actual_directOrbitProjection_localSectionThrough ψ w μ hm hFree,
    actual_directOrbitProjection_mfderiv_surjective ψ w μ hm hFree⟩

#print axioms literalDirectOrbitAtlas
end CannasHarness.Smooth.Ch24ActualDirectOrbitAtlasRaw

