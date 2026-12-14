import CannasHarness.Chapter24ActualDirectZeroLevel

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualDirectZeroLevelRaw
open Ch24ActualDirectZeroLevel

variable {D E G M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (hFree : ∀ x : M, μ x = 0 → ∀ g : G, ψ.action g x = x → g = 1)

theorem literalDirectZeroLevelGeometry :
    let Z := {x : M // μ x = 0}
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ (D →L[ℝ] ℝ)))
    letI : ChartedSpace F Z := actualDirectZeroLevelAtlas ψ w μ hm hFree
    let j : Z → M := Subtype.val
    IsManifold 𝓘(ℝ,F) ∞ Z ∧ IsEmbedding j ∧ ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ j ∧
      range j = μ ⁻¹' {0} ∧
      (∀ p : Z, ∃ a : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,(D →L[ℝ] ℝ) × F)
          M ((D →L[ℝ] ℝ) × F) ∞,
        p.val ∈ a.source ∧ (∀ x ∈ a.source, (a x).1 = μ x) ∧
        (chartAt F p).source = j ⁻¹' a.source ∧
        (chartAt F p).target = (fun v ↦ (0,v)) ⁻¹' a.target ∧
        (∀ p' ∈ (chartAt F p).source, chartAt F p p' = (a p'.val).2) ∧
        ∀ v ∈ (chartAt F p).target, j ((chartAt F p).symm v) = a.symm (0,v)) ∧
      ∀ p : Z, let J : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) j p
        let B : E →L[ℝ] (D →L[ℝ] ℝ) := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val
        Surjective B ∧ Injective J ∧ J.toLinearMap.range = B.toLinearMap.ker ∧
          ∃ T : F ≃L[ℝ] B.toLinearMap.ker, ∀ v : F, (T v).val = J v := by
  dsimp only
  let g := actual_directZeroLevel_inclusion_geometry ψ w μ hm hFree
  refine ⟨actual_directZeroLevel_isManifold ψ w μ hm hFree,
    g.1,g.2.1,g.2.2.1,actual_directZeroLevel_local_split ψ w μ hm hFree,?_⟩
  intro p
  exact ⟨actual_directZeroLevel_rank ψ w μ hm hFree p,(g.2.2.2 p).1,(g.2.2.2 p).2,
    actualDirectZeroLevelTangentKernelEquiv ψ w μ hm hFree p,
    actual_directZeroLevel_tangentKernelEquiv_apply ψ w μ hm hFree p⟩

#print axioms literalDirectZeroLevelGeometry
end CannasHarness.Smooth.Ch24ActualDirectZeroLevelRaw

