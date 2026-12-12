import CannasHarness.Chapter09CompactEntourageControl
import Mathlib.Topology.Connected.LocallyConnected
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology UniformSpace Uniformity
open scoped SetRel
namespace CannasHarness.Smooth.Ch09CompactNearIdentityTopology

/-- Local injectivity on a genuine open cover, together with a constructed
uniform point-neighborhood of identity, implies global injectivity.
The nearby map is not assumed injective or a graph. -/
theorem local_injective_near_identity {X ι : Type*} [UniformSpace X] [CompactSpace X]
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hCover : (univ : Set X) ⊆ ⋃ i, U i) :
    ∃ A ∈ 𝓤 X, ∀ f : X → X, (∀ i, InjOn f (U i)) →
      (∀ x, (f x,x) ∈ A) → Function.Injective f := by
  obtain ⟨D,hD,hDC⟩ := lebesgue_number_lemma isCompact_univ hU hCover
  obtain ⟨A,hA,hAs,hAA⟩ := comp_symm_mem_uniformity_sets hD
  refine ⟨A,hA,?_⟩
  intro f hInj hNear x y hxy
  letI : SetRel.IsSymm A := hAs
  obtain ⟨i,hi⟩ := hDC x (mem_univ x)
  have hxx : x ∈ ball x D := refl_mem_uniformity hD
  have hyy : y ∈ ball x D := by
    apply hAA
    refine ⟨f x, SetRel.symm A (hNear x), ?_⟩
    rw [hxy]
    exact hNear y
  exact hInj i (hi hxx) (hi hyy) hxy

/-- The component relation has a genuine uniform neighborhood of the diagonal
on a compact locally connected space. No connectedness assumption is used. -/
theorem same_component_near_identity {X : Type*} [UniformSpace X] [CompactSpace X]
    [LocallyConnectedSpace X] :
    ∃ A ∈ 𝓤 X, ∀ f : X → X, (∀ x, (f x,x) ∈ A) →
      ∀ x, connectedComponent x = connectedComponent (f x) := by
  have hN (x : X) (_ : x ∈ (univ : Set X)) : connectedComponent x ∈ 𝓝 x :=
    isOpen_connectedComponent.mem_nhds mem_connectedComponent
  obtain ⟨D,hD,hDC⟩ := lebesgue_number_lemma_nhds isCompact_univ hN
  refine ⟨Prod.swap ⁻¹' D,tendsto_swap_uniformity hD,?_⟩
  intro f hNear x
  obtain ⟨z,hz⟩ := hDC x (mem_univ x)
  have hx : x ∈ connectedComponent z := hz (refl_mem_uniformity hD)
  have hfx : f x ∈ connectedComponent z := hz (hNear x)
  exact (connectedComponent_eq hx).symm.trans (connectedComponent_eq hfx)

/-- For an actual continuous open endomap, compactness makes its image clopen.
The constructed point-neighborhood ensures that image meets every connected
component, hence gives actual surjectivity even on a disconnected base. -/
theorem open_surjective_near_identity {X : Type*} [UniformSpace X] [CompactSpace X]
    [T2Space X] [LocallyConnectedSpace X] :
    ∃ A ∈ 𝓤 X, ∀ f : X → X, Continuous f → IsOpenMap f →
      (∀ x, (f x,x) ∈ A) → Function.Surjective f := by
  obtain ⟨A,hA,hAC⟩ := same_component_near_identity (X := X)
  refine ⟨A,hA,?_⟩
  intro f hf hOpen hNear x
  have hCl : IsClopen (range f) := ⟨(isCompact_range hf).isClosed,hOpen.isOpen_range⟩
  have hComp := hAC f hNear x
  have hx : x ∈ connectedComponent (f x) := hComp ▸ mem_connectedComponent
  exact hCl.connectedComponent_subset (mem_range_self x) hx

#print axioms local_injective_near_identity
#print axioms same_component_near_identity
#print axioms open_surjective_near_identity
end CannasHarness.Smooth.Ch09CompactNearIdentityTopology
