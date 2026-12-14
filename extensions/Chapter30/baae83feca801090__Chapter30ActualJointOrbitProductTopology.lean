import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Constructions.SumProd

/-! A true equivariant product parametrization of a total space
descends to the actual product topology on its orbit quotient.
No quotient atlas or properness is used in this topological step. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology

variable (G : Type*) {Z X B : Type*} [Group G]
  [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace B]
  [MulAction G Z] [MulAction G X]

/-- The actual Mathlib orbit relation quotient with its quotient
topology, not a chosen orbit representative model. -/
abbrev BookBandOrbitQuotient (Y : Type*) [MulAction G Y] :=
  Quotient (MulAction.orbitRel G Y)

def bookBandOrbitClass {Y : Type*} [MulAction G Y] (y : Y) : BookBandOrbitQuotient G Y :=
  Quotient.mk (MulAction.orbitRel G Y) y

theorem book_band_orbit_class_eq_iff {Y : Type*} [MulAction G Y] (x y : Y) :
    bookBandOrbitClass G x = bookBandOrbitClass G y ↔ ∃ g : G, g • y = x :=
  Quotient.eq'

theorem book_band_orbit_class_surjective {Y : Type*} [MulAction G Y] :
    Surjective (bookBandOrbitClass G : Y → BookBandOrbitQuotient G Y) := by
  intro u
  refine Quotient.inductionOn' u (fun x => ?_)
  exact ⟨x,rfl⟩

theorem book_band_orbit_class_continuous {Y : Type*} [TopologicalSpace Y] [MulAction G Y] :
    Continuous (bookBandOrbitClass G : Y → BookBandOrbitQuotient G Y) :=
  continuous_quotient_mk'

/-- Saturations of open sets are actual unions of translates. -/
theorem book_band_orbit_class_isOpenMap {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousConstSMul G Y] :
    IsOpenMap (bookBandOrbitClass G : Y → BookBandOrbitQuotient G Y) := by
  intro U hU
  have ht : IsQuotientMap (bookBandOrbitClass G : Y → BookBandOrbitQuotient G Y) :=
    isQuotientMap_quotient_mk'
  apply ht.isCoinducing.isOpen_preimage.mp
  have hs : (bookBandOrbitClass G : Y → BookBandOrbitQuotient G Y) ⁻¹'
      (bookBandOrbitClass G '' U) = ⋃ g : G, (fun y : Y => g • y) '' U :=
    MulAction.quotient_preimage_image_eq_union_mul (G:=G) U
  rw [hs]
  exact isOpen_iUnion fun g => isOpenMap_smul g U hU

/-- The actual inverse of the supplied product parametrization,
followed by orbit class on the level and the unchanged clock. -/
def bookOrbitBandReadout (e : Z × B ≃ₜ X) (x : X) : BookBandOrbitQuotient G Z × B :=
  (bookBandOrbitClass G (e.symm x).1,(e.symm x).2)

variable {G} (e : Z × B ≃ₜ X)
variable (he : ∀ (g : G) (z : Z) (b : B), e (g • z,b) = g • e (z,b))
include he

theorem book_orbit_band_readout_fibres (x y : X) :
    bookOrbitBandReadout G e x = bookOrbitBandReadout G e y ↔
      ∃ g : G, g • y = x := by
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    obtain ⟨g,hg⟩ := (book_band_orbit_class_eq_iff G (e.symm x).1 (e.symm y).1).mp h₁
    refine ⟨g,?_⟩
    calc
      g • y = g • e (e.symm y) := congrArg (g • ·) (e.apply_symm_apply y).symm
      _ = e (g • (e.symm y).1,(e.symm y).2) := (he g _ _).symm
      _ = e (e.symm x) := congrArg e (Prod.ext hg h₂.symm)
      _ = x := e.apply_symm_apply x
  · rintro ⟨g,rfl⟩
    have h : e.symm (g • y) = (g • (e.symm y).1,(e.symm y).2) := by
      apply e.injective
      rw [e.apply_symm_apply,he,e.apply_symm_apply]
    change (bookBandOrbitClass G (e.symm (g • y)).1,(e.symm (g • y)).2) =
      (bookBandOrbitClass G (e.symm y).1,(e.symm y).2)
    rw [h]
    exact Prod.ext ((book_band_orbit_class_eq_iff G _ _).mpr ⟨g,rfl⟩) rfl

/-- The actual quotient-coordinate map descended from the raw readout. -/
def bookOrbitBandProductMap :
    BookBandOrbitQuotient G X → BookBandOrbitQuotient G Z × B :=
  Quotient.lift (bookOrbitBandReadout G e) fun x y h =>
    (book_orbit_band_readout_fibres e he x y).mpr h

theorem book_orbit_band_product_map_apply (x : X) :
    bookOrbitBandProductMap e he (bookBandOrbitClass G x) = bookOrbitBandReadout G e x :=
  rfl

/-- Joint homeomorphism of the real orbit quotient with the product
of the original level quotient and the physical parameter space. -/
def bookOrbitBandProductHomeomorph [ContinuousConstSMul G Z] :
    BookBandOrbitQuotient G X ≃ₜ BookBandOrbitQuotient G Z × B := by
  let f := bookOrbitBandProductMap e he
  let p : X → BookBandOrbitQuotient G X := bookBandOrbitClass G
  have hpC : Continuous p := book_band_orbit_class_continuous G
  have hpS : Surjective p := book_band_orbit_class_surjective G
  have hReadC : Continuous (bookOrbitBandReadout G e) :=
    ((book_band_orbit_class_continuous G).comp (continuous_fst.comp e.symm.continuous)).prodMk
      (continuous_snd.comp e.symm.continuous)
  have hId : IsOpenMap (id : B → B) := fun U hU => by simpa only [Set.image_id] using hU
  have hReadO : IsOpenMap (bookOrbitBandReadout G e) :=
    ((book_band_orbit_class_isOpenMap G).prodMap hId).comp e.symm.isOpenMap
  have hF : Continuous f := (isQuotientMap_quotient_mk' (s:=MulAction.orbitRel G X)).continuous_iff.mpr hReadC
  have hOpen : IsOpenMap f := by
    intro U hU
    have hI : bookOrbitBandReadout G e '' (p ⁻¹' U) = f '' U := by
      change (f ∘ p) '' (p ⁻¹' U) = f '' U
      rw [Set.image_comp,hpS.image_preimage]
    exact hI ▸ hReadO _ (hU.preimage hpC)
  have hi : Injective f := by
    intro a b
    obtain ⟨x,rfl⟩ := hpS a
    obtain ⟨y,rfl⟩ := hpS b
    intro h
    exact (book_band_orbit_class_eq_iff G x y).mpr
      ((book_orbit_band_readout_fibres e he x y).mp h)
  have hs : Surjective f := by
    rintro ⟨a,b⟩
    obtain ⟨z,hz⟩ := book_band_orbit_class_surjective G a
    refine ⟨p (e (z,b)),?_⟩
    change bookOrbitBandReadout G e (e (z,b)) = (a,b)
    unfold bookOrbitBandReadout
    rw [e.symm_apply_apply]
    exact Prod.ext hz rfl
  exact (Equiv.ofBijective f ⟨hi,hs⟩).toHomeomorphOfContinuousOpen hF hOpen

theorem book_orbit_band_product_homeomorph_readout [ContinuousConstSMul G Z] (x : X) :
    bookOrbitBandProductHomeomorph e he (bookBandOrbitClass G x) = bookOrbitBandReadout G e x :=
  rfl

end Cannas.ActualBookNearbyFree
