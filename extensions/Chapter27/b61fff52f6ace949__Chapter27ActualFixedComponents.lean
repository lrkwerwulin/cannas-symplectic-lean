import CannasHarness.Chapter27ActualFixedLocusCoordinates
import CannasHarness.Chapter27ActualTangentGeneratorKernel
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Connected.LocPathConnected
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27FixedComponents
open Ch27MorseFixed Ch27MorseGenerator Ch27GeneralConvexity
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The genuine inherited-topology fixed locus is locally connected.
Constructed fixed-locus charts identify each actual open neighborhood
with an actual open subset of a genuine real normed fixed subspace;
no supplied atlas or local-connectivity assumption is used. -/
theorem actualFixedSet_locallyConnected (ψ : SmoothAction D G E M) :
    LocallyConnectedSpace (originalFixedSet ψ) := by
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  intro p U hU
  obtain ⟨e,hp,_hzero,_he,_hi,_hInv,_hfix,H,_hH,_hHi⟩ :=
    exists_actual_fixed_locus_coordinates ψ p p.2
  let A : Set (originalFixedSet ψ) := Subtype.val ⁻¹' e.source
  have hA : IsOpen A := e.open_source.preimage continuous_subtype_val
  let T : Set (fixedVectorSubspace
    (CannasHarness.Chapter28CompactFixedTangentAverage.fixedTangentRepresentation ψ p p.2)) :=
    Subtype.val ⁻¹' e.target
  have hT : IsOpen T := e.open_target.preimage continuous_subtype_val
  letI : LocallyConnectedSpace T := hT.locallyConnectedSpace
  let H' : A ≃ₜ T := H
  letI : LocallyConnectedSpace A := H'.isOpenEmbedding.locallyConnectedSpace
  let a : A := ⟨p,hp⟩
  have hUa : (Subtype.val ⁻¹' U : Set A) ∈ 𝓝 a :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hU
  obtain ⟨V,hVU,hV,haV,hVC⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance a _ hUa
  refine ⟨Subtype.val '' V,?_,hA.isOpenEmbedding_subtypeVal.isOpenMap _ hV,?_,
    hVC.image _ continuous_subtype_val.continuousOn⟩
  · rintro q ⟨v,hv,rfl⟩
    exact hVU hv
  · exact ⟨a,haV,rfl⟩

/-- Every genuine connected fixed component is open in the actual fixed
locus. This is NOT a statement that fixed components are open in M. -/
theorem actualFixedComponent_open (ψ : SmoothAction D G E M)
    (p : originalFixedSet ψ) : IsOpen (connectedComponent p) := by
  letI := actualFixedSet_locallyConnected ψ
  exact isOpen_connectedComponent

/-- Actual compact-Hausdorff original manifolds have only finitely many
fixed connected components; not a supplied finite list of fixed points. -/
theorem actualFixedComponents_finite [T2Space M] [CompactSpace M]
    (ψ : SmoothAction D G E M) : Finite (ConnectedComponents (originalFixedSet ψ)) := by
  letI := actualFixedSet_locallyConnected ψ
  letI : CompactSpace (originalFixedSet ψ) :=
    isCompact_iff_compactSpace.mp (originalFixedSet_closed ψ).isCompact
  infer_instance

omit [CompleteSpace E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Each genuine fixed connected component is compact in its inherited
topology when the original manifold is compact Hausdorff. -/
theorem actualFixedComponent_compact [T2Space M] [CompactSpace M]
    (ψ : SmoothAction D G E M) (p : originalFixedSet ψ) :
    IsCompact (connectedComponent p) := by
  letI : CompactSpace (originalFixedSet ψ) :=
    isCompact_iff_compactSpace.mp (originalFixedSet_closed ψ).isCompact
  exact isClosed_connectedComponent.isCompact

omit [CompleteSpace E] [IsTopologicalGroup G] [CompactSpace G] in
/-- On an actual Hamiltonian circle manifold the original native critical
set, not just coordinate critical points, equals the genuine fixed set. -/
theorem actualCircleCriticalSet_eq_fixed [FiniteDimensional ℝ E] [PreconnectedSpace G]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0) :
    momentCriticalSet (E := E) μ X = originalFixedSet ψ := by
  ext p
  exact one_dimensional_critical_iff_fixed ψ w μ hμ hdim X hX p

/-- Consequently the ORIGINAL critical locus has finitely many genuine
connected components, on an actual compact Hausdorff circle manifold. -/
theorem actualCircleCriticalComponents_finite [FiniteDimensional ℝ E] [PreconnectedSpace G]
    [T2Space M] [CompactSpace M]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0) :
    Finite (ConnectedComponents (momentCriticalSet (E := E) μ X)) := by
  rw [actualCircleCriticalSet_eq_fixed ψ w μ hμ hdim X hX]
  exact actualFixedComponents_finite ψ
#print axioms actualFixedSet_locallyConnected
#print axioms actualFixedComponent_open
#print axioms actualFixedComponents_finite
#print axioms actualFixedComponent_compact
#print axioms actualCircleCriticalSet_eq_fixed
#print axioms actualCircleCriticalComponents_finite
end CannasHarness.Smooth.Ch27FixedComponents
