import CannasHarness.Chapter09NoncompactTubeBook
import Mathlib.Topology.LocallyClosed
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09EmbeddedLocallyClosed

section Topological
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [LocallyCompactSpace X] [T2Space Y]

/-- An ACTUAL embedding of a locally compact space has locally closed
range in a Hausdorff ambient space. No local coordinate or closed-image
witness is supplied. -/
theorem embedding_range_locallyClosed (f : X→Y) (hf : Topology.IsEmbedding f) :
    IsLocallyClosed (range f) := by
  apply ((isLocallyClosed_tfae (range f)).out 3 0).mp
  rintro _ ⟨p,rfl⟩
  obtain ⟨K,hK,hpK⟩ := exists_compact_mem_nhds p
  obtain ⟨U,hU,hpre⟩ := hf.isInducing.isOpen_iff.mp (isOpen_interior (s := K))
  have hpU : f p∈U := by
    have hpi : p∈interior K := mem_interior_iff_mem_nhds.mpr hpK
    rwa [← hpre] at hpi
  have hsub : U∩range f⊆f '' K := by
    rintro _ ⟨hy,⟨q,rfl⟩⟩
    refine ⟨q,?_,rfl⟩
    apply interior_subset
    rw [← hpre]
    exact hy
  refine ⟨U,hpU,hU,?_⟩
  intro y hy
  have hc : y∈closure (U∩range f) := hU.inter_closure hy
  have hi : y∈f '' K := by
    have hclosed : IsClosed (f '' K) := (hK.image hf.continuous).isClosed
    exact hclosed.closure_subset (closure_mono hsub hc)
  exact image_subset_range f K hi

def ambientOpen (f : X→Y) (hf : Topology.IsEmbedding f) : TopologicalSpace.Opens Y :=
  ⟨coborder (range f),(embedding_range_locallyClosed f hf).isOpen_coborder⟩

def lift (f : X→Y) (hf : Topology.IsEmbedding f) : X→ambientOpen f hf :=
  fun p=>⟨f p,subset_coborder (mem_range_self p)⟩

theorem lift_isClosedEmbedding (f : X→Y) (hf : Topology.IsEmbedding f) :
    Topology.IsClosedEmbedding (lift f hf) := by
  have hcomp : (Subtype.val : ambientOpen f hf→Y) ∘ lift f hf=f := rfl
  have he : Topology.IsEmbedding (lift f hf) := by
    apply (Topology.IsEmbedding.subtypeVal.of_comp_iff).mp
    exact hf
  refine ⟨he,?_⟩
  have hr : range (lift f hf)=(Subtype.val : ambientOpen f hf→Y) ⁻¹' range f := by
    ext y
    constructor
    · rintro ⟨p,rfl⟩
      exact mem_range_self p
    · rintro ⟨p,hp⟩
      exact ⟨p,Subtype.ext hp⟩
  rw [hr]
  exact isClosed_preimage_val_coborder

theorem lift_isProper (f : X→Y) (hf : Topology.IsEmbedding f) :
    IsProperMap (lift f hf) := (lift_isClosedEmbedding f hf).isProperMap

end Topological

section Native
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem native_embedding_locallyClosed (i : N→M) (hi : IsSmoothEmbedding (E := E) (F := F) i) :
    IsLocallyClosed (range i) := by
  letI : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional IF
  exact embedding_range_locallyClosed i hi.2

end Native
#print axioms embedding_range_locallyClosed
#print axioms lift_isClosedEmbedding
#print axioms lift_isProper
#print axioms native_embedding_locallyClosed
end CannasHarness.Smooth.Ch09EmbeddedLocallyClosed
