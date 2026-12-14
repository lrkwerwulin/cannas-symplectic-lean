import CannasHarness.Chapter28ActualExposedNeighborsOfFiniteHull
import CannasHarness.Chapter28ActualOriginalMomentFiniteConvexHull

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1350000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter28ActualOriginalMomentRealIncidence
open CannasHarness.Chapter28OriginalOrbitCenteredConeChart
open CannasHarness.Chapter28ActualRangeConeVertexFiniteness
open CannasHarness.Chapter28ActualOriginalMomentFiniteConvexHull
open CannasHarness.Chapter28ActualVertexMonotoneGraph
open CannasHarness.Chapter28ActualWholeEdgeFromEndpointGerms
open CannasHarness.Chapter28ActualExposedNeighborsOfFiniteHull

variable {G M E ι : Type*}
  [Group G] [MulAction G M] [TopologicalSpace M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]

/-- On the literal original moment image, the true inward axes at
each exact attained vertex biject with its exposed whole-edge
neighbors. Every opposite endpoint is selected, not assumed.
The real local orthant basis is supplied at each actual vertex. -/
theorem actualOriginalMoment_complete_real_exposed_neighbors
    (μ : M → E) (hInv : ∀ g : G, ∀ x : M, μ (g • x) = μ x) (hμ : Continuous μ)
    (hC : Convex ℝ (range μ))
    (w : ∀ x : MulAction.orbitRel.Quotient G M,
      OriginalOrbitCenteredConeChart (originalOrbitMomentReadout μ hInv) x)
    (B : originalRangeExtremePoints (range μ) → Module.Basis ι ℝ E)
    (hG : ∀ p : originalRangeExtremePoints (range μ),
      ActualFullInwardVertexGerm (range μ) p.val (B p))
    (p : originalRangeExtremePoints (range μ)) :
    ∃ e : ι ≃ {q : E // ActualExposedWholeEdge (range μ) p.val q},
      ∀ i : ι, ∃ (q : originalRangeExtremePoints (range μ)) (s : ℝ),
        (e i).val = q.val ∧ 0 < s ∧ q.val = p.val+s • B p i ∧
          ∃! j : ι, ∃ t : ℝ, 0 < t ∧ p.val = q.val+t • B q j ∧ s • B p i = -(t • B q j) := by
  classical
  obtain ⟨hV,hHull⟩ := actualOriginalMoment_eq_finite_exact_vertex_hull μ hInv hμ hC w
  let V := hV.toFinset
  let inc : V → originalRangeExtremePoints (range μ) :=
    fun q => ⟨q.val,hV.mem_toFinset.mp q.property⟩
  let BX : V → Module.Basis ι ℝ E := fun q => B (inc q)
  let pV : V := ⟨p.val,hV.mem_toFinset.mpr p.property⟩
  have hHP : range μ = convexHull ℝ (V : Set E) := by
    change range μ = convexHull ℝ (hV.toFinset : Set E)
    rwa [hV.coe_toFinset]
  have hp : inc pV = p := Subtype.ext rfl
  obtain ⟨e,hE⟩ := actualFiniteHull_real_exposed_neighbors (range μ) V hHP hV.coe_toFinset
    BX (fun q => hG (inc q)) pV
  refine ⟨e,fun i => ?_⟩
  obtain ⟨q,s,he,hs,hFr,hBack⟩ := hE i
  refine ⟨inc q,s,he,hs,?_,?_⟩
  · simpa only [BX,hp] using hFr
  · simpa only [BX,hp] using hBack

#print axioms actualOriginalMoment_complete_real_exposed_neighbors
end CannasHarness.Chapter28ActualOriginalMomentRealIncidence
