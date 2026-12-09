import CannasHarness.CodexAIGCChapter24NativeOrbitQuotientTopology

/-! A literal equivariant homeomorphism induces a homeomorphism on
the original orbit quotients and commutes with their projections. -/

set_option autoImplicit false
noncomputable section
open Set Topology

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {H X Y : Type*} [Group H] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction H X] [MulAction H Y]

/-- Transporting the actual action by an equivariant homeomorphism
gives an actual homeomorphism of its orbit quotients. -/
def equivariantOrbitQuotientHomeomorph (e : X ≃ₜ Y)
    (he : ∀ h : H, ∀ x : X, e (h • x) = h • e x) :
    Quotient (MulAction.orbitRel H X) ≃ₜ Quotient (MulAction.orbitRel H Y) := by
  let Q := Quotient (MulAction.orbitRel H X)
  let R := Quotient (MulAction.orbitRel H Y)
  let π : X → Q := Quotient.mk (MulAction.orbitRel H X)
  let ρ : Y → R := Quotient.mk (MulAction.orbitRel H Y)
  have hi (h : H) (y : Y) : e.symm (h • y) = h • e.symm y := by
    apply e.injective
    rw [e.apply_symm_apply,he,e.apply_symm_apply]
  have hf (x x' : X) (hx : MulAction.orbitRel H X x x') :
      MulAction.orbitRel H Y (e x) (e x') := by
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hx)
    exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
      ⟨g,(he g x').symm.trans (congrArg e hg)⟩)
  have hb (y y' : Y) (hy : MulAction.orbitRel H Y y y') :
      MulAction.orbitRel H X (e.symm y) (e.symm y') := by
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hy)
    exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
      ⟨g,(hi g y').symm.trans (congrArg e.symm hg)⟩)
  let f : Q → R := Quotient.map e hf
  let b : R → Q := Quotient.map e.symm hb
  have hπ : IsQuotientMap π := isQuotientMap_quotient_mk'
  have hρ : IsQuotientMap ρ := isQuotientMap_quotient_mk'
  refine ⟨⟨f,b,?_,?_⟩,hπ.continuous_iff.mpr (hρ.continuous.comp e.continuous),
    hρ.continuous_iff.mpr (hπ.continuous.comp e.symm.continuous)⟩
  · intro q
    obtain ⟨x,rfl⟩ := hπ.surjective q
    change π (e.symm (e x)) = π x
    rw [e.symm_apply_apply]
  · intro r
    obtain ⟨y,rfl⟩ := hρ.surjective r
    change ρ (e (e.symm y)) = ρ y
    rw [e.apply_symm_apply]

theorem equivariantOrbitQuotientHomeomorph_mk (e : X ≃ₜ Y)
    (he : ∀ h : H, ∀ x : X, e (h • x) = h • e x) (x : X) :
    equivariantOrbitQuotientHomeomorph e he (Quotient.mk (MulAction.orbitRel H X) x) =
      Quotient.mk (MulAction.orbitRel H Y) (e x) := rfl

end CannasHarness.Smooth.Ch24FiniteSlice
