import CannasHarness.NativeBochnerAverageChart
import Mathlib.Topology.OpenPartialHomeomorph.Basic

noncomputable section
open Set Filter
open scoped Topology

namespace CannasHarness.NativeDelzant

variable {G M E : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [TopologicalSpace M] [TopologicalSpace E] [MulAction G M]

/-- A single genuine chart around a common fixed point gives an open
coordinate domain on which the whole compact group acts. Every coordinate
map is the original action conjugated by that same partial homeomorphism. -/
theorem compactAction_invariant_chart_coordinates
    (c : OpenPartialHomeomorph M E)
    (hc : Continuous (fun a : G × M => a.1 • a.2))
    (p : M) (hp : ∀ g : G, g • p = p) (hpc : p ∈ c.source) :
    let f : G → E → E := fun g x => c (g • c.symm x)
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ c.source ∧
      (∀ g : G, ∀ x ∈ V, g • x ∈ V) ∧
      IsOpen (c '' V) ∧ (c p ∈ c '' V) ∧
      (∀ g : G, f g (c p) = c p) ∧
      (∀ g : G, ∀ x ∈ c '' V, f g x ∈ c '' V) ∧
      (∀ g h : G, ∀ x ∈ c '' V, f g (f h x) = f (g*h) x) ∧
      ContinuousOn (fun a : G × E => f a.1 a.2) ((univ : Set G) ×ˢ (c '' V)) := by
  dsimp only
  obtain ⟨V,hV,hpV,hVc,hgV⟩ :=
    compactAction_invariant_open_neighborhood hc p hp c.open_source hpc
  have ha (g : G) (x : M) (hx : x ∈ V) : g • x ∈ V := (hgV g x).2 hx
  have hcs (x : M) (hx : x ∈ V) : c.symm (c x) = x := c.left_inv (hVc hx)
  have htarget : c '' V ⊆ c.target := by
    rintro _ ⟨x,hx,rfl⟩
    exact c.map_source (hVc hx)
  refine ⟨V,hV,hpV,hVc,ha,c.isOpen_image_of_subset_source hV hVc,⟨p,hpV,rfl⟩,
    ?_,?_,?_,?_⟩
  · intro g
    rw [hcs p hpV, hp g]
  · rintro g _ ⟨x,hx,rfl⟩
    rw [hcs x hx]
    exact ⟨g • x,ha g x hx,rfl⟩
  · rintro g h _ ⟨x,hx,rfl⟩
    rw [hcs x hx, hcs _ (ha h x hx), mul_smul]
  · have hsymm : ContinuousOn (fun a : G × E => c.symm a.2)
        ((univ : Set G) ×ˢ (c '' V)) :=
      c.continuousOn_symm.comp continuous_snd.continuousOn
        (fun _ h => htarget h.2)
    have hprod : ContinuousOn (fun a : G × E => (a.1, c.symm a.2))
        ((univ : Set G) ×ˢ (c '' V)) :=
      continuous_fst.continuousOn.prodMk hsymm
    have happ : ContinuousOn (fun a : G × E => a.1 • c.symm a.2)
        ((univ : Set G) ×ˢ (c '' V)) := hc.comp_continuousOn hprod
    apply c.continuousOn.comp happ
    rintro ⟨g,y⟩ ⟨_,hy⟩
    obtain ⟨x,hx,rfl⟩ := hy
    change g • c.symm (c x) ∈ c.source
    rw [hcs x hx]
    exact hVc (ha g x hx)

end CannasHarness.NativeDelzant
