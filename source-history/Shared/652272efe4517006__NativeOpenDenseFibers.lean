import CannasHarness.NativeCompactFiberGerm
import Mathlib.Topology.Separation.Regular

open Set Filter Topology

namespace CannasHarness.NativeOpenDenseFibers

open NativeCompactFiberGerm

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [T2Space X] [T2Space Y]

/-- For a continuous open map from a compact Hausdorff space, failure
of fiber preconnectedness is open in the target. -/
theorem isOpen_nonpreconnected_fibers (f : X → Y) (hf : Continuous f) (ho : IsOpenMap f) :
    IsOpen {y : Y | ¬ IsPreconnected (f ⁻¹' ({y} : Set Y))} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  let S := f ⁻¹' ({y} : Set Y)
  have hS : IsClosed S := isClosed_singleton.preimage hf
  have hbad : ¬ IsPreconnected S := hy
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hS] at hbad
  push Not at hbad
  obtain ⟨A,B,hA,hB,hcover,hAB,hnotA,hnotB⟩ := hbad
  obtain ⟨U,V,hU,hV,hAU,hBV,hUV⟩ := normal_separation hA hB hAB
  have hsub : S ⊆ U ∪ V := hcover.trans (union_subset_union hAU hBV)
  obtain ⟨W,hW,hyW,hWsplit⟩ := fibers_respect_two_open_pieces f hf y hU hV hUV hsub
  obtain ⟨x,hx,hxA⟩ := not_subset.mp hnotA
  obtain ⟨z,hz,hzB⟩ := not_subset.mp hnotB
  have hyU : y ∈ f '' U := ⟨z,hAU ((hcover hz).resolve_right hzB), hz⟩
  have hyV : y ∈ f '' V := ⟨x,hBV ((hcover hx).resolve_left hxA), hx⟩
  have hN : W ∩ (f '' U ∩ f '' V) ∈ 𝓝 y :=
    (hW.inter ((ho U hU).inter (ho V hV))).mem_nhds ⟨hyW,hyU,hyV⟩
  filter_upwards [hN] with w hw
  intro hfw
  obtain ⟨u,hu,huw⟩ := hw.2.1
  obtain ⟨v,hv,hvw⟩ := hw.2.2
  rcases hWsplit w hw.1 hfw with h | h
  · exact Set.disjoint_left.mp hUV (h hvw) hv
  · exact Set.disjoint_left.mp hUV hu (h huw)

/-- Preconnected fibers over a dense set suffice for an open continuous
map as above. The dense set can exclude every singular value. -/
theorem all_preconnected_fibers_of_dense (f : X → Y) (hf : Continuous f) (ho : IsOpenMap f)
    {D : Set Y} (hD : Dense D) (h : ∀ y ∈ D, IsPreconnected (f ⁻¹' {y})) :
    ∀ y : Y, IsPreconnected (f ⁻¹' {y}) := by
  intro y
  by_contra hn
  obtain ⟨z,hzD,hzb⟩ := hD.exists_mem_open (isOpen_nonpreconnected_fibers f hf ho) ⟨y,hn⟩
  exact hzb (h z hzD)

/-- Apply the conclusion precisely to the relative topology of the image.
The condition is openness of the range restriction, not ambient openness. -/
theorem connected_fibers_of_dense_in_image (f : X → Y) (hf : Continuous f)
    (ho : IsOpenMap (Set.rangeFactorization f))
    {D : Set (range f)} (hD : Dense D)
    (h : ∀ y ∈ D, IsConnected (f ⁻¹' {(y : Y)})) :
    ∀ y ∈ range f, IsConnected (f ⁻¹' {y}) := by
  have eq (y : range f) : Set.rangeFactorization f ⁻¹' {y} = f ⁻¹' {(y : Y)} := by
    ext x
    simp [Subtype.ext_iff, Set.rangeFactorization]
  have hpre := all_preconnected_fibers_of_dense (Set.rangeFactorization f)
    (hf.subtype_mk _) ho hD (fun y hy => by rw [eq]; exact (h y hy).2)
  intro y hy
  rcases hy with ⟨x,rfl⟩
  refine ⟨⟨x,rfl⟩,?_⟩
  exact eq ⟨f x,mem_range_self x⟩ ▸ hpre ⟨f x,mem_range_self x⟩

end CannasHarness.NativeOpenDenseFibers
