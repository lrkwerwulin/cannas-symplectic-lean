import CannasHarness.Chapter27ActualFixedLocusCoordinates

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7500000

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HigherRank
open Ch27MorseFixed
open CannasHarness.Chapter28CompactFixedTangentAverage

variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- The interior of the TRUE compact-group fixed locus is closed. At a
limit of interior fixed points the genuine Bochner fixed subspace
contains an actual Euclidean open subset, hence it fills the entire
chart. No supplied analytic uniqueness or one-jet rigidity. -/
theorem actual_compact_fixed_interior_clopen (ψ : SmoothAction D G E M) :
    IsClopen (interior (originalFixedSet ψ)) := by
  refine ⟨isClosed_of_closure_subset ?_,isOpen_interior⟩
  intro p hp
  have hpFix : p∈originalFixedSet ψ :=
    closure_minimal interior_subset (originalFixedSet_closed ψ) hp
  have hpAll : ∀ g : G, ψ.action g p=p := hpFix
  obtain ⟨c,hpc,_hc0,_hc,_hci,_hInv,hSlice,_H⟩ := exists_actual_fixed_locus_coordinates ψ p hpAll
  let F := fixedVectorSubspace (fixedTangentRepresentation ψ p hpAll)
  let U := c.source ∩ interior (originalFixedSet ψ)
  have hU : IsOpen U := c.open_source.inter isOpen_interior
  have hUn : U.Nonempty := (mem_closure_iff_nhds.mp hp) c.source (c.open_source.mem_nhds hpc)
  have hIm : IsOpen (c '' U) := (c.isOpen_image_iff_of_subset_source inter_subset_left).mpr hU
  have hImF : c '' U ⊆ F := by
    rintro z ⟨q,hq,rfl⟩
    exact (hSlice q hq.1).mp (interior_subset hq.2)
  have hF : F=⊤ := F.eq_top_of_nonempty_interior'
    ((hUn.image c).mono (interior_maximal hImF hIm))
  have hCF : c.source ⊆ originalFixedSet ψ := by
    intro q hq
    apply (hSlice q hq).mpr
    change c q∈F
    rw [hF]
    exact Submodule.mem_top
  exact interior_maximal hCF c.open_source hpc

/-- If a genuine compact action is not globally trivial, its actual
simultaneous fixed locus has empty interior on a connected manifold. -/
theorem actual_proper_compact_fixed_closed_empty_interior [ConnectedSpace M]
    (ψ : SmoothAction D G E M) (h : ∃ (p : M) (g : G), ψ.action g p≠p) :
    IsClosed (originalFixedSet ψ) ∧ interior (originalFixedSet ψ)=∅ := by
  refine ⟨originalFixedSet_closed ψ,?_⟩
  by_contra hn
  have hU := (actual_compact_fixed_interior_clopen ψ).eq_univ (nonempty_iff_ne_empty.mpr hn)
  obtain ⟨p,g,hp⟩ := h
  have hpF : p∈originalFixedSet ψ := interior_subset (hU.symm ▸ mem_univ p)
  exact hp (hpF g)

#print axioms actual_compact_fixed_interior_clopen
#print axioms actual_proper_compact_fixed_closed_empty_interior
end CannasHarness.Smooth.Ch27HigherRank
