import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Regular

/-! Topological separator used in the singular-value step. No assumption of
nearby vector fibers meeting both sides is used. -/
set_option autoImplicit false
open Set

namespace CannasHarness.SingularFiberNeighborhood

/-- If a closed map from a normal space has a disconnected fiber, two
disjoint ambient opens cover the preimage of an entire open neighborhood
of the value and each meets the original fiber. -/
theorem exists_separating_tube
    {X Y : Type*} [TopologicalSpace X] [NormalSpace X]
    [TopologicalSpace Y] [T1Space Y]
    (f : X → Y) (hf : Continuous f) (hclosed : IsClosedMap f) (c : Y)
    (h : ¬ IsPreconnected (f ⁻¹' {c})) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
      ((f ⁻¹' {c}) ∩ U).Nonempty ∧ ((f ⁻¹' {c}) ∩ V).Nonempty ∧
      ∃ B : Set Y, IsOpen B ∧ c ∈ B ∧ f ⁻¹' B ⊆ U ∪ V := by
  classical
  rw [isPreconnected_closed_iff] at h
  push Not at h
  obtain ⟨U₀, V₀, hU₀, hV₀, hc, h1, h2, hn⟩ := h
  let A := f ⁻¹' {c}
  have hA : IsClosed A := isClosed_singleton.preimage hf
  have hd : Disjoint (A ∩ U₀) (A ∩ V₀) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    have hx0 : x ∈ f ⁻¹' {c} ∩ (U₀ ∩ V₀) := ⟨hx.1, hx.2, hy.2⟩
    rw [hn] at hx0
    exact hx0
  obtain ⟨U,V,hU,hV,hsU,hsV,hUV⟩ := normal_separation (hA.inter hU₀) (hA.inter hV₀) hd
  have hAU : A ⊆ U ∪ V := by
    intro x hx
    rcases hc hx with hxu | hxv
    · exact Or.inl (hsU ⟨hx,hxu⟩)
    · exact Or.inr (hsV ⟨hx,hxv⟩)
  let B := (f '' (U ∪ V)ᶜ)ᶜ
  have hB : IsOpen B := (hclosed _ (hU.union hV).isClosed_compl).isOpen_compl
  have hcB : c ∈ B := by
    rintro ⟨x,hx,hxc⟩
    exact hx (hAU (show x ∈ A from hxc))
  have hpre : f ⁻¹' B ⊆ U ∪ V := by
    intro x hx
    by_contra he
    exact hx ⟨x,he,rfl⟩
  refine ⟨U,V,hU,hV,hUV,?_,?_,B,hB,hcB,hpre⟩
  · obtain ⟨x,hx⟩ := h1
    exact ⟨x,hx.1,hsU hx⟩
  · obtain ⟨x,hx⟩ := h2
    exact ⟨x,hx.1,hsV hx⟩

/-- A connected witness in a small preimage neighborhood suffices to rule
out a singular separation. The witness need not be a single fiber. -/
theorem preconnected_fiber_of_crossing_sets
    {X Y : Type*} [TopologicalSpace X] [NormalSpace X]
    [TopologicalSpace Y] [T1Space Y]
    (f : X → Y) (hf : Continuous f) (hclosed : IsClosedMap f) (c : Y)
    (hcross : ∀ U V : Set X, IsOpen U → IsOpen V →
      ((f ⁻¹' {c}) ∩ U).Nonempty → ((f ⁻¹' {c}) ∩ V).Nonempty →
      ∀ B : Set Y, IsOpen B → c ∈ B →
        ∃ K : Set X, IsPreconnected K ∧ K ⊆ f ⁻¹' B ∧
          (K ∩ U).Nonempty ∧ (K ∩ V).Nonempty) :
    IsPreconnected (f ⁻¹' {c}) := by
  by_contra h
  obtain ⟨U,V,hU,hV,hUV,h1,h2,B,hB,hc,hpre⟩ := exists_separating_tube f hf hclosed c h
  obtain ⟨K,hK,hKB,hKU,hKV⟩ := hcross U V hU hV h1 h2 B hB hc
  have hn := hK U V hU hV (hKB.trans hpre) hKU hKV
  obtain ⟨x,_,hxU,hxV⟩ := hn
  exact Set.disjoint_left.mp hUV hxU hxV

end CannasHarness.SingularFiberNeighborhood
