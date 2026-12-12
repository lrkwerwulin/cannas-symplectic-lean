import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Hausdorff
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6200000
noncomputable section
open Set Function Filter Topology
namespace CannasHarness.Smooth.Ch27ActualFiniteLevelStack

variable {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y] [T2Space Y]

/-- An actual compact subset with connected image and connected
nonempty fibers is connected. The map to its ORIGINAL image is a true
closed surjective quotient, deduced from actual compactness, not a
given interval fibration or local product. -/
theorem actual_compact_set_connected_of_image_and_fibers
    (K : Set M) (hK : IsCompact K)
    (f : M → Y) (hf : ContinuousOn f K)
    (hI : IsConnected (f '' K))
    (hFib : ∀ y ∈ f '' K, IsConnected (K ∩ f ⁻¹' {y})) :
    IsConnected K := by
  let I := f '' K
  let g : K → I := fun x => ⟨f x.1,⟨x.1,x.2,rfl⟩⟩
  have hg : Continuous g := hf.restrict.subtype_mk _
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : ConnectedSpace I := isConnected_iff_connectedSpace.mp hI
  have hSurj : Surjective g := by
    rintro ⟨y,hy⟩
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨⟨x,hx⟩,rfl⟩
  have hq : IsQuotientMap g := by
    refine isQuotientMap_iff_isClosed.mpr ⟨hSurj,?_⟩
    intro A
    refine ⟨fun h => h.preimage hg,?_⟩
    intro h
    have hC := hg.isClosedMap _ h
    rwa [image_preimage_eq _ hSurj] at hC
  have hG (y : I) : IsConnected (g ⁻¹' ({y} : Set I)) := by
    have hfib := hFib y.1 y.2
    have he : Subtype.val '' (g ⁻¹' ({y} : Set I)) = K ∩ f ⁻¹' ({y.1} : Set Y) := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x.2,mem_singleton_iff.mpr (congrArg Subtype.val (mem_singleton_iff.mp hx))⟩
      · rintro ⟨hz,hfz⟩
        exact ⟨⟨z,hz⟩,mem_singleton_iff.mpr (Subtype.ext (mem_singleton_iff.mp hfz)),rfl⟩
    refine ⟨?_,Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
    · obtain ⟨x,hx⟩ := hfib.nonempty
      exact ⟨⟨x,hx.1⟩,mem_singleton_iff.mpr (Subtype.ext (mem_singleton_iff.mp hx.2))⟩
    · rw [he]
      exact hfib.isPreconnected
  have hu : IsConnected (g ⁻¹' (univ : Set I)) :=
    hq.1.isConnected_preimage_of_isClosed hG isClosed_univ isConnected_univ
  have hu' : IsConnected (univ : Set K) := by simpa only [preimage_univ] using hu
  exact isConnected_iff_connectedSpace.mpr (connectedSpace_iff_univ.mpr hu')

#print axioms actual_compact_set_connected_of_image_and_fibers
end CannasHarness.Smooth.Ch27ActualFiniteLevelStack
