import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Topology.Homeomorph.Lemmas

set_option autoImplicit false
open Set Filter TopologicalSpace
open scoped Topology
namespace CannasHarness.Smooth.Ch27CofinalProductChart

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Shrink the target to a product of prescribed open neighborhoods. The
source is the genuine inverse image, not a condition on a total extension. -/
theorem exists_restrict_target_product (a : OpenPartialHomeomorph X (Y × Z))
    (x : X) (hx : x ∈ a.source) (O : Set X)
    {A : Set Y} {B : Set Z} (hoA : IsOpen A) (hoB : IsOpen B) (hy : a x ∈ A ×ˢ B)
    (hAB : A ×ˢ B ⊆ a.target ∩ a.symm ⁻¹' O) :
    ∃ U : Opens X, x ∈ U ∧ (U : Set X) ⊆ O ∧
      ∃ e : (U : Set X) ≃ₜ A × B,
        ∀ z : (U : Set X), a z ∈ a.target ∧ a.symm (a z) = z ∧
          (e z).1.val = (a z).1 ∧ (e z).2.val = (a z).2 := by
  let b := (a.symm.restrOpen (A ×ˢ B) (hoA.prod hoB)).symm
  have ht : b.target = A ×ˢ B := by
    change (a.symm.restrOpen (A ×ˢ B) (hoA.prod hoB)).source = A ×ˢ B
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.mpr (hAB.trans inter_subset_left)
  have hb : ∀ y, b.symm y = a.symm y := fun _ ↦ rfl
  have hab : ∀ z, b z = a z := fun _ ↦ rfl
  let U : Opens X := ⟨b.source, b.open_source⟩
  have hx' : x ∈ U := by
    have hh : a x ∈ b.target := ht.symm ▸ hy
    show x ∈ b.source
    have h := b.symm.mapsTo hh
    change b.symm (a x) ∈ b.source at h
    simpa only [hb, a.left_inv hx] using h
  have hU : (U : Set X) ⊆ O := by
    intro z hz
    have hh : b z ∈ A ×ˢ B := ht ▸ b.mapsTo hz
    have hop : a.symm (b z) ∈ O := (hAB hh).2
    rwa [← hb, b.left_inv hz] at hop
  let e := b.toHomeomorphSourceTarget.trans ((Homeomorph.setCongr ht).trans (Homeomorph.Set.prod A B))
  refine ⟨U,hx',hU,e,?_⟩
  intro z
  have hh : b z ∈ A ×ˢ B := ht ▸ b.mapsTo z.property
  refine ⟨?_, ?_, rfl, rfl⟩
  · rw [← hab]
    exact (hAB hh).1
  · rw [← hab, ← hb]
    exact b.left_inv z.property

end CannasHarness.Smooth.Ch27CofinalProductChart
