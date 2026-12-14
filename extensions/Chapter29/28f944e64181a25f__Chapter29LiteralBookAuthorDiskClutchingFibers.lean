import CannasHarness.Chapter29LiteralBookAuthorDiskClutchingParameters

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1950000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookAuthorDiskClutchingFibers
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookSpherePhysicalLatitude
open CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorSphereEquatorClutching
open CannasHarness.Chapter29LiteralBookPhysicalHemisphereDisk
open CannasHarness.Chapter29LiteralBookAuthorClosedHemisphereProducts
open CannasHarness.Chapter29LiteralBookAuthorDiskClutchingParameters

abbrev BookAuthorDisjointDisks := BookAuthorDiskProduct ⊕ BookAuthorDiskProduct

def bookAuthorDisjointDisksEval : BookAuthorDisjointDisks → BookAuthorIntervalLevel :=
  Sum.elim (bookAuthorDiskEval false) (bookAuthorDiskEval true)

def bookAuthorDisjointDisksBase : BookAuthorDisjointDisks → BookRoundSphere :=
  Sum.elim (bookAuthorDiskBase false ∘ Prod.snd) (bookAuthorDiskBase true ∘ Prod.snd)

theorem bookAuthorDisjointDisksEval_continuous : Continuous bookAuthorDisjointDisksEval :=
  (bookAuthorDiskEval_continuous false).sumElim (bookAuthorDiskEval_continuous true)

theorem bookAuthorDisjointDisksEval_base (a : BookAuthorDisjointDisks) :
    bookAuthorNativeProjection (bookAuthorDisjointDisksEval a) = bookAuthorDisjointDisksBase a := by
  cases a
  · exact bookAuthorDiskEval_base false _
  · exact bookAuthorDiskEval_base true _

theorem bookAuthorDisjointDisksEval_surjective : Surjective bookAuthorDisjointDisksEval := by
  intro w
  rcases le_total 0 (bookSphereHeight (bookAuthorNativeProjection w)) with hn|hs
  · let W : BookAuthorClosedHemisphereLevel false := ⟨w,hn⟩
    let e := bookAuthorDiskProductHomeomorph false
    refine ⟨Sum.inl (e.symm W),?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply W)
  · let W : BookAuthorClosedHemisphereLevel true := ⟨w,hs⟩
    let e := bookAuthorDiskProductHomeomorph true
    refine ⟨Sum.inr (e.symm W),?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply W)

/-- The directly specified gluing pairs. In complex boundary
coordinates the north representative (v,u) joins the south
representative (vu, conjugate u), with the same physical u. -/
def bookAuthorDiskGlue (a b : BookAuthorDisjointDisks) : Prop :=
  ∃ v u : BookUnitPhase,
    a = Sum.inl (v,bookAuthorDiskBoundary false u) ∧
    b = Sum.inr (bookGeometricPhaseProduct v u,bookAuthorDiskBoundary true u)

theorem bookAuthorDiskGlue_sound {a b : BookAuthorDisjointDisks} (h : bookAuthorDiskGlue a b) :
    bookAuthorDisjointDisksEval a = bookAuthorDisjointDisksEval b := by
  obtain ⟨v,u,rfl,rfl⟩ := h
  exact bookAuthorDiskEval_boundary_forward v u

/-- There are no further identifications of north with south. A
common actual level point has zero height, so the boundary
representative and target phase are exactly the prescribed ones. -/
theorem bookAuthorDiskGlue_cross_iff (a b : BookAuthorDiskProduct) :
    bookAuthorDiskEval false a = bookAuthorDiskEval true b ↔
      bookAuthorDiskGlue (Sum.inl a) (Sum.inr b) := by
  constructor
  · intro h
    let p := bookAuthorNativeProjection (bookAuthorDiskEval false a)
    have hn : 0 ≤ bookSphereHeight p := bookAuthorDiskEval_base_mem false a
    have hs : bookSphereHeight p ≤ 0 := by
      change bookSphereHeight (bookAuthorNativeProjection (bookAuthorDiskEval false a)) ≤ 0
      rw [h]
      exact bookAuthorDiskEval_base_mem true b
    obtain ⟨u,hu⟩ := (bookPhysicalLatitudeHomeomorph bookAuthorEquator_zero_mem).surjective
      (⟨p,le_antisymm hs hn⟩ : BookPhysicalLatitude 0)
    have hp : (bookAuthorSphereEquatorOverOverlap u).val = p := congrArg Subtype.val hu
    have hD : a.2 = bookAuthorDiskBoundary false u := by
      apply bookAuthorDiskBase_injective false
      rw [bookAuthorDiskBoundary_base,hp]
      exact (bookAuthorDiskEval_base false a).symm
    have ha : a = (a.1,bookAuthorDiskBoundary false u) := Prod.ext rfl hD
    refine ⟨a.1,u,congrArg Sum.inl ha,?_⟩
    apply congrArg Sum.inr
    apply bookAuthorDiskEval_injective true
    calc
      bookAuthorDiskEval true b = bookAuthorDiskEval false a := h.symm
      _ = bookAuthorDiskEval false (a.1,bookAuthorDiskBoundary false u) :=
        congrArg (bookAuthorDiskEval false) ha
      _ = bookAuthorDiskEval true (bookGeometricPhaseProduct a.1 u,bookAuthorDiskBoundary true u) :=
        bookAuthorDiskEval_boundary_forward a.1 u
  · intro h
    exact bookAuthorDiskGlue_sound h

theorem bookAuthorDisjointDisksEval_eq_iff (a b : BookAuthorDisjointDisks) :
    bookAuthorDisjointDisksEval a = bookAuthorDisjointDisksEval b ↔
      a = b ∨ bookAuthorDiskGlue a b ∨ bookAuthorDiskGlue b a := by
  constructor
  · intro h
    cases a with
    | inl x =>
      cases b with
      | inl y =>
        exact Or.inl (congrArg Sum.inl (bookAuthorDiskEval_injective false h))
      | inr y =>
        exact Or.inr (Or.inl ((bookAuthorDiskGlue_cross_iff x y).mp h))
    | inr x =>
      cases b with
      | inl y =>
        exact Or.inr (Or.inr ((bookAuthorDiskGlue_cross_iff y x).mp h.symm))
      | inr y =>
        exact Or.inl (congrArg Sum.inr (bookAuthorDiskEval_injective true h))
  · rintro (rfl | h | h)
    · rfl
    · exact bookAuthorDiskGlue_sound h
    · exact (bookAuthorDiskGlue_sound h).symm

#print axioms bookAuthorDisjointDisksEval_continuous
#print axioms bookAuthorDisjointDisksEval_base
#print axioms bookAuthorDisjointDisksEval_surjective
#print axioms bookAuthorDiskGlue_sound
#print axioms bookAuthorDiskGlue_cross_iff
#print axioms bookAuthorDisjointDisksEval_eq_iff
end CannasHarness.Chapter29LiteralBookAuthorDiskClutchingFibers
