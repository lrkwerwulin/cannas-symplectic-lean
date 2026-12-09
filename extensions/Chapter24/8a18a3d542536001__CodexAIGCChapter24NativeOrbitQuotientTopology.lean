import Mathlib.Topology.Algebra.ConstMulAction

/-! A continuous choice of local slice representative and exact orbit
identification give a genuine open chart in the original orbit quotient
topology. No separately imposed quotient topology is used. -/

set_option autoImplicit false
open Set Topology

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]

/-- The actual restricted subgroup action on the invariant slice. -/
@[reducible] def sliceRestrictedAction (H : Subgroup G) (S : Set X)
    (hS : ∀ h : H, MapsTo ((h : G) • ·) S S) : MulAction H S where
  smul h x := ⟨(h : G) • x.val,hS h x.property⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul (g : G) (h : G) x.val)

variable [ContinuousConstSMul G X]

/-- If an open neighborhood continuously retracts along orbits to a
slice, and identifications on that slice are precisely by a subgroup,
the induced quotient map embeds the slice quotient as a genuine open
subset of the original action quotient. -/
theorem exists_sliceQuotient_openEmbedding (H : Subgroup G) (S : Set X)
    (hInv : ∀ h : H, MapsTo ((h : G) • ·) S S)
    (hOnly : ∀ x ∈ S, ∀ y ∈ S, ∀ g : G, g • x = y → g ∈ H)
    (U : Set X) (hU : IsOpen U) (hSU : S ⊆ U)
    (r : U → S) (hr : Continuous r)
    (hrFix : ∀ x : S, (r ⟨x.val,hSU x.property⟩).val = x.val)
    (hrOrb : ∀ x : U, ∃ g : G, g • x.val = (r x).val) :
    letI := sliceRestrictedAction H S hInv
    let Q := Quotient (MulAction.orbitRel H S)
    let B := Quotient (MulAction.orbitRel G X)
    ∃ j : Q → B, IsOpenEmbedding j ∧
      ∀ x : S, j (Quotient.mk (MulAction.orbitRel H S) x) =
        Quotient.mk (MulAction.orbitRel G X) x.val := by
  letI := sliceRestrictedAction H S hInv
  let Q := Quotient (MulAction.orbitRel H S)
  let B := Quotient (MulAction.orbitRel G X)
  let π : X → B := Quotient.mk (MulAction.orbitRel G X)
  let σ : S → Q := Quotient.mk (MulAction.orbitRel H S)
  let α : S → B := π ∘ Subtype.val
  have hπ : IsOpenQuotientMap π := MulAction.isOpenQuotientMap_quotientMk
  have hσ : IsQuotientMap σ := isQuotientMap_quotient_mk'
  have hEq (x y : X) (g : G) (he : g • x = y) : π x = π y :=
    (Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g,he⟩))).symm
  let j : Q → B := Quotient.lift α (by
    intro x y h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    have he : (g : G) • y.val = x.val := congrArg Subtype.val hg
    exact (hEq y.val x.val g.val he).symm)
  have hJ (x : S) : j (σ x) = α x := rfl
  have hC : Continuous j := hσ.continuous_iff.mpr (hπ.continuous.comp continuous_subtype_val)
  have hI : Function.Injective j := by
    intro x y h
    obtain ⟨x,rfl⟩ := hσ.surjective x
    obtain ⟨y,rfl⟩ := hσ.surjective y
    change π x.val = π y.val at h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
    have hgH : g ∈ H := hOnly y.val y.property x.val x.property g hg
    apply Quotient.sound
    exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
      ⟨⟨g,hgH⟩,Subtype.ext hg⟩)
  have hα : IsOpenMap α := by
    intro A hA
    let E : Set X := Subtype.val '' (r ⁻¹' A : Set U)
    have hE : IsOpen E := hU.isOpenEmbedding_subtypeVal.isOpenMap _ (hA.preimage hr)
    have hIm : π '' E = α '' A := by
      ext b
      constructor
      · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
        have hx' : r x ∈ A := hx
        obtain ⟨g,hg⟩ := hrOrb x
        exact ⟨r x,hx',(hEq x.val (r x).val g hg).symm⟩
      · rintro ⟨x,hx,rfl⟩
        let y : U := ⟨x.val,hSU x.property⟩
        have he : r y = x := Subtype.ext (hrFix x)
        refine ⟨x.val,⟨y,?_,rfl⟩,rfl⟩
        change r y ∈ A
        rw [he]
        exact hx
    rw [← hIm]
    exact hπ.isOpenMap E hE
  have hO : IsOpenMap j := by
    intro A hA
    have hE : j '' A = α '' (σ ⁻¹' A) := by
      calc
        j '' A = j '' (σ '' (σ ⁻¹' A)) :=
          congrArg (fun V : Set Q ↦ j '' V) (image_preimage_eq _ hσ.surjective).symm
        _ = α '' (σ ⁻¹' A) := image_image ..
    rw [hE]
    exact hα _ (hA.preimage hσ.continuous)
  exact ⟨j,IsOpenEmbedding.of_continuous_injective_isOpenMap hC hI hO,hJ⟩

end CannasHarness.Smooth.Ch24FiniteSlice
