import CannasHarness.CodexAIGCChapter27CriticalHeightGerm
import Mathlib.Topology.LocallyConstant.Basic

set_option autoImplicit false
set_option warningAsError true
open Set TopologicalSpace

namespace CannasHarness.Smooth.Ch27CriticalHeight

variable {X : Type*} [TopologicalSpace X]

abbrev CentralFiber (h : X → ℝ) (c : ℝ) := {x : X // h x = c}

def sidesOf {h : X → ℝ} {c : ℝ} (x : CentralFiber h c) : Bool → Prop :=
  fun right ↦ SidePresent h x.val right

/-- Each ambient open chart uses one choice of signed directions
throughout its actual central level. The chart is not required to be definite. -/
def HasSideClassifyingCover (h : X → ℝ) (c : ℝ) : Prop :=
  ∀ x : CentralFiber h c, ∃ U : Opens X, x.val ∈ U ∧
    ∃ support : Bool → Prop,
      ∀ (y : CentralFiber h c), y.val ∈ U → ∀ b, SidePresent h y.val b ↔ support b

theorem locallyConstant_sidesOf {h : X → ℝ} {c : ℝ} (H : HasSideClassifyingCover h c) :
    IsLocallyConstant (sidesOf (h := h) (c := c)) := by
  apply (IsLocallyConstant.iff_exists_open _).2
  intro x
  obtain ⟨U,hx,S,hS⟩ := H x
  refine ⟨Subtype.val ⁻¹' (U : Set X),U.isOpen.preimage continuous_subtype_val,hx,?_⟩
  intro y hy
  funext b
  exact propext ((hS y hy b).trans (hS x hx b).symm)

/-- The intrinsic choice of height sides is constant on any preconnected
part of the actual central fiber once the local chart rules are known. -/
theorem sidesOf_eq_on_preconnected {h : X → ℝ} {c : ℝ} (H : HasSideClassifyingCover h c)
    {C : Set (CentralFiber h c)} (hC : IsPreconnected C)
    {x y : CentralFiber h c} (hx : x ∈ C) (hy : y ∈ C) :
    sidesOf x = sidesOf y :=
  (locallyConstant_sidesOf H).apply_eq_of_isPreconnected hC hx hy

theorem sidePresent_iff_on_connectedComponent {h : X → ℝ} {c : ℝ} (H : HasSideClassifyingCover h c)
    {x y : CentralFiber h c} (hy : y ∈ connectedComponent x) (right : Bool) :
    SidePresent h x.val right ↔ SidePresent h y.val right := by
  have hh : sidesOf x = sidesOf y :=
    sidesOf_eq_on_preconnected H isPreconnected_connectedComponent mem_connectedComponent hy
  exact Iff.of_eq (congrFun hh right)

end CannasHarness.Smooth.Ch27CriticalHeight
