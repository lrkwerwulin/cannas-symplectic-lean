import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Separation.Hausdorff

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

namespace CannasHarness.Topology.Ch27RegularFiberDensity

/-- Connected fibers along a dense set extend to a fiber at which
every point is locally open toward the target. No openness at other
fibers or limiting homeomorphism is asserted. -/
theorem connected_fiber_of_dense_and_locallyOpen
    {X Y : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (f : X → Y) (hf : Continuous f)
    (good : Set Y) (hg : Dense good)
    (hConn : ∀ z ∈ good, IsPreconnected (f ⁻¹' {z}))
    (y : Y) (hy : y ∈ range f)
    (hOpen : ∀ x, f x = y → ∀ U : Set X, IsOpen U → x ∈ U → f '' U ∈ 𝓝 y) :
    IsConnected (f ⁻¹' {y}) := by
  classical
  let F := f ⁻¹' ({y} : Set Y)
  have hF : IsCompact F := (isClosed_singleton.preimage hf).isCompact
  obtain ⟨p,hp⟩ := hy
  refine ⟨⟨p,hp⟩,?_⟩
  by_contra hn
  rw [isPreconnected_closed_iff] at hn
  push Not at hn
  obtain ⟨A,B,hA,hB,hcover,hneA,hneB,hsep⟩ := hn
  have hAB : Disjoint (F ∩ A) (F ∩ B) := by
    refine disjoint_left.mpr (fun z hz hz' ↦ ?_)
    exact (Set.not_nonempty_iff_eq_empty.mpr hsep) ⟨z,hz.1,hz.2,hz'.2⟩
  obtain ⟨U,V,hU,hV,hAU,hBV,hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hF.inter_right hA) (hF.inter_right hB) hAB
  have hUVF : F ⊆ U ∪ V := by
    intro x hx
    rcases hcover hx with hxA | hxB
    · exact Or.inl (hAU ⟨hx,hxA⟩)
    · exact Or.inr (hBV ⟨hx,hxB⟩)
  let O : Set Y := (f '' (U ∪ V)ᶜ)ᶜ
  have hO : IsOpen O :=
    ((hU.union hV).isClosed_compl.isCompact.image hf).isClosed.isOpen_compl
  have hyO : y ∈ O := by
    rintro ⟨x,hx,he⟩
    exact hx (hUVF he)
  obtain ⟨x,hxF,hxA⟩ := hneA
  obtain ⟨z,hzF,hzB⟩ := hneB
  have hNu := hOpen x hxF U hU (hAU ⟨hxF,hxA⟩)
  have hNv := hOpen z hzF V hV (hBV ⟨hzF,hzB⟩)
  obtain ⟨w,hwGood,hw⟩ := hg.inter_nhds_nonempty (inter_mem (hO.mem_nhds hyO) (inter_mem hNu hNv))
  obtain ⟨hwO,⟨u,hu,huEq⟩,⟨v,hv,hvEq⟩⟩ := hw
  have hW : f ⁻¹' {w} ⊆ U ∪ V := by
    intro q hq
    by_contra hh
    exact hwO ⟨q,hh,hq⟩
  obtain ⟨q,_,hqu,hqv⟩ := hConn w hwGood U V hU hV hW ⟨u,huEq,hu⟩ ⟨v,hvEq,hv⟩
  exact (disjoint_left.mp hUV) hqu hqv

end CannasHarness.Topology.Ch27RegularFiberDensity
