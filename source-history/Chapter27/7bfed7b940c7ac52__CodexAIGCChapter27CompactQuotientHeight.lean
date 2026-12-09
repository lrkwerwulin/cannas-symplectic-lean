import CannasHarness.CodexAIGCChapter27LevelComponentQuotient
import Mathlib.Topology.Homeomorph.Lemmas

set_option autoImplicit false
set_option warningAsError true
open Set Topology

namespace CannasHarness.Smooth.Ch27LevelComponentQuotient

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] [T2Space B]

/-- A compact piece whose slices are contained in single actual level
components maps homeomorphically, in the ambient quotient topology,
onto its supported height subset. The ambient quotient need not be T2. -/
theorem exists_compact_quotient_height_homeomorph
    (h : X → B) (hh : Continuous h) (W : Set X) (hc : IsCompact W)
    (hu : ∀ x ∈ W, ∀ y ∈ W, h x = h y → SameLevelComponent h x y) :
    ∃ e : ↥(project h '' W) ≃ₜ ↥(h '' W),
      ∀ z, (e z : B) = descendedHeight h (z : LevelQuotient h) := by
  classical
  let K := project h '' W
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp (hc.image (continuous_project h))
  have hm (z : ↥K) : descendedHeight h z.val ∈ h '' W := by
    obtain ⟨x, hx, he⟩ := z.property
    exact ⟨x, hx, he ▸ (descendedHeight_project h x).symm⟩
  let f (z : ↥K) : ↥(h '' W) := ⟨descendedHeight h z.val, hm z⟩
  have hi : Function.Injective f := by
    intro z z' eq
    have hv : descendedHeight h z.val = descendedHeight h z'.val := congrArg Subtype.val eq
    obtain ⟨x, hx, hq⟩ := z.property
    obtain ⟨y, hy, hq'⟩ := z'.property
    rw [← hq, ← hq'] at hv
    change h x = h y at hv
    apply Subtype.ext
    exact hq.symm.trans (((project_eq_iff h x y).mpr (hu x hx y hy hv)).trans hq')
  have hs : Function.Surjective f := by
    intro t
    obtain ⟨x, hx, he⟩ := t.property
    exact ⟨⟨project h x, ⟨x, hx, rfl⟩⟩, Subtype.ext he⟩
  let E := Equiv.ofBijective f ⟨hi, hs⟩
  have hE : Continuous E :=
    ((continuous_descendedHeight h hh).comp continuous_subtype_val).subtype_mk hm
  exact ⟨hE.homeoOfEquivCompactToT2, fun _ ↦ rfl⟩

end CannasHarness.Smooth.Ch27LevelComponentQuotient
