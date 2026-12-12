import CannasHarness.Chapter27ActualHW21OriginalSubgroupSymplecticComponents

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 5200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHW21SubgroupComponentsRAW
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27HW21ArbitraryFixed
open CannasHarness.Smooth.Ch27HW21OriginalFixed
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
local instance : ChartedSpace (CircleProductModel K) (K → Circle) := standardCircleProductChartedSpace K

/-- Fixed locus of any subgroup of the original torus is a symplectic
submanifold, allowing different dimensions on different components.
Uses the literal inherited fixed subtype, the literal inclusion, and
native smoothness, closedness and nondegeneracy of exactly its pullback. -/
theorem rawOriginalHW21_2 (ψ : SmoothAction (CircleProductModel K) (K → Circle) E M)
    (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w) (G : Subgroup (K → Circle)) :
    let S : Set M := {q | ∀ g : G, ψ.action g q = q}
    IsClosed S ∧ ∀ p : S,
      IsOpen (connectedComponent p) ∧
      let F := hw21SubgroupFixedTangent ψ G p.val
      ∃ atlas : ChartedSpace F (connectedComponent p),
        letI := atlas
        ∃ smooth : IsManifold 𝓘(ℝ,F) ∞ (connectedComponent p),
          letI := smooth
          let i : {r : S // r ∈ connectedComponent p} → M := fun q => q.val.val
          Topology.IsClosedEmbedding i ∧ ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i ∧
          (∀ q : {r : S // r ∈ connectedComponent p},
            Function.Injective (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i q) ∧
            LinearMap.range (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i q).toLinearMap =
              hw21SubgroupFixedTangent ψ G q.val.val) ∧
          ∃ wFix : SymplecticForm F (connectedComponent p), wFix.form = Form.pullback (E := F) i w.form := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine ⟨hw21SubgroupFix_closed ψ G,?_⟩
  intro p
  refine ⟨hw21FixedComponent_open ψ G p,hw21ComponentChartedSpace ψ G p,
    hw21Component_isManifold ψ G p,hw21ComponentInclusion_isClosedEmbedding ψ G p,
    hw21ComponentInclusion_contMDiff ψ G p,?_,?_⟩
  · intro q
    exact ⟨hw21ComponentInclusion_mfderiv_injective ψ G p q,hw21ComponentInclusion_mfderiv_range ψ G p q⟩
  · exact ⟨hw21OriginalFixedComponentSymplecticForm ψ G w hψ p,
      hw21OriginalFixedComponent_form_eq_originalPullback ψ G w hψ p⟩

#print axioms rawOriginalHW21_2
end CannasHW21SubgroupComponentsRAW
