import CannasHarness.Chapter24ActualDirectZeroLevelAction

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Topology Manifold ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualDirectZeroLevelActionRaw
open Ch24ActualDirectZeroLevel Ch24ActualDirectZeroLevelAction

variable {D E G M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (hFree : ∀ x : M, μ x = 0 → ∀ g : G, ψ.action g x = x → g = 1)

theorem literalDirectZeroLevelAction :
    let Z := {x : M // μ x = 0}
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ (D →L[ℝ] ℝ)))
    letI : ChartedSpace F Z := actualDirectZeroLevelAtlas ψ w μ hm hFree
    let j : Z → M := Subtype.val
    let a := actualDirectZeroLevelSmoothAction ψ w μ hm hFree
    (∀ (g : G) (p : Z), j (a.action g p) = ψ.action g (j p)) ∧
    ContMDiff (ModelWithCorners.prod 𝓘(ℝ,D) 𝓘(ℝ,F)) 𝓘(ℝ,F) ∞
      (fun z : G × Z ↦ a.action z.1 z.2) ∧
    (∀ (g : G) (p : Z), a.action g p = p → g = 1) ∧
    IsProperMap (fun z : G × Z ↦ (a.action z.1 z.2,z.2)) ∧
    ∀ (X : D) (p : Z), (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) j p) (a.fundamental X p) =
      ψ.fundamental X (j p) := by
  letI := actualDirectZeroLevelAtlas ψ w μ hm hFree
  exact ⟨actual_directZeroLevelAction_inclusion ψ w μ hm hFree,
    (actualDirectZeroLevelSmoothAction ψ w μ hm hFree).smooth,
    actual_directZeroLevelAction_free ψ w μ hm hFree,
    actual_directZeroLevelAction_proper ψ w μ hm hFree,
    actual_directZeroLevelAction_generator ψ w μ hm hFree⟩

#print axioms literalDirectZeroLevelAction
end CannasHarness.Smooth.Ch24ActualDirectZeroLevelActionRaw

