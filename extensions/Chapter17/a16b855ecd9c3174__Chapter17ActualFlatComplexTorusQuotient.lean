import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Normed.Group.AddCircle

/-! Literal full-lattice additive quotient of complex n-space.
The mark is any continuous real linear coordinate isomorphism
to 2n real coordinates, not a complex-linear choice, since the
lattice is an integral lattice of full real rank. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

noncomputable section
open Set Function Topology

namespace CannasHarness.Ch17ActualFlatComplexTorus

abbrev FlatTorusComplexPlane (n : ℕ) := Fin n → ℂ
abbrev FlatTorusRealPlane (n : ℕ) := Fin (2*n) → ℝ
abbrev FlatTorusPeriodProduct (n : ℕ) := Fin (2*n) → AddCircle (1:ℝ)
abbrev FlatTorusMark (n : ℕ) := FlatTorusComplexPlane n ≃L[ℝ] FlatTorusRealPlane n

variable {n : ℕ}

def flatTorusCoordinateHom (L : FlatTorusMark n) :
    FlatTorusComplexPlane n →+ FlatTorusPeriodProduct n where
  toFun z j := ((L z j : ℝ) : AddCircle (1:ℝ))
  map_zero' := by funext j; simp
  map_add' x y := by
    funext j
    change ((L (x+y) j : ℝ) : AddCircle (1:ℝ)) =
      ((L x j : ℝ) : AddCircle (1:ℝ)) + ((L y j : ℝ) : AddCircle (1:ℝ))
    rw [map_add,Pi.add_apply,AddCircle.coe_add]

def flatTorusLattice (L : FlatTorusMark n) : AddSubgroup (FlatTorusComplexPlane n) :=
  (flatTorusCoordinateHom L).ker

abbrev ActualFlatComplexTorus (L : FlatTorusMark n) :=
  FlatTorusComplexPlane n ⧸ flatTorusLattice L

def flatTorusProjection (L : FlatTorusMark n) : FlatTorusComplexPlane n → ActualFlatComplexTorus L :=
  QuotientAddGroup.mk

theorem flatTorusLattice_membership_iff (L : FlatTorusMark n) (z : FlatTorusComplexPlane n) :
    z ∈ flatTorusLattice L ↔ ∃ k : Fin (2*n) → ℤ, ∀ j, L z j = (k j:ℝ) := by
  constructor
  · intro hz
    have h0 : flatTorusCoordinateHom L z = 0 := hz
    have hc (j : Fin (2*n)) : ((L z j : ℝ) : AddCircle (1:ℝ)) = 0 := congrFun h0 j
    have hK (j : Fin (2*n)) : ∃ m : ℤ, L z j = (m:ℝ) := by
      obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).1 (hc j)
      exact ⟨m,by simpa [zsmul_eq_mul] using hm.symm⟩
    choose k hk using hK
    exact ⟨k,hk⟩
  · rintro ⟨k,hk⟩
    change flatTorusCoordinateHom L z = 0
    funext j
    change ((L z j : ℝ) : AddCircle (1:ℝ)) = 0
    exact (AddCircle.coe_eq_zero_iff (1:ℝ)).2 ⟨k j,by rw [hk j]; simp [zsmul_eq_mul]⟩

theorem flatTorusLattice_is_literal_integer_span (L : FlatTorusMark n) (z : FlatTorusComplexPlane n) :
    z ∈ flatTorusLattice L ↔ ∃ k : Fin (2*n) → ℤ, z = L.symm (fun j => (k j:ℝ)) := by
  rw [flatTorusLattice_membership_iff]
  refine exists_congr fun k => ⟨?_,?_⟩
  · intro h
    apply L.injective
    rw [L.apply_symm_apply]
    exact funext h
  · intro h j
    rw [h,L.apply_symm_apply]

theorem flatTorusProjection_eq_iff (L : FlatTorusMark n) (x y : FlatTorusComplexPlane n) :
    flatTorusProjection L x = flatTorusProjection L y ↔ x-y ∈ flatTorusLattice L :=
  QuotientAddGroup.eq_iff_sub_mem

theorem flatTorusProjection_open_quotient (L : FlatTorusMark n) :
    IsOpenQuotientMap (flatTorusProjection L) :=
  QuotientAddGroup.isOpenQuotientMap_mk

theorem flatTorusCoordinateHom_open_quotient (L : FlatTorusMark n) :
    IsOpenQuotientMap (flatTorusCoordinateHom L) := by
  have h : IsOpenQuotientMap (fun x : ℝ => (x : AddCircle (1:ℝ))) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  have hPi := IsOpenQuotientMap.piMap (fun _ : Fin (2*n) => h)
  exact ⟨hPi.surjective.comp L.surjective,hPi.continuous.comp L.continuous,
    hPi.isOpenMap.comp L.toHomeomorph.isOpenMap⟩

def flatTorusPeriodCoordinates (L : FlatTorusMark n) :
    ActualFlatComplexTorus L ≃+ FlatTorusPeriodProduct n :=
  QuotientAddGroup.liftEquiv (flatTorusLattice L) (flatTorusCoordinateHom_open_quotient L).surjective rfl

theorem flatTorusPeriodCoordinates_projection (L : FlatTorusMark n) (z : FlatTorusComplexPlane n) :
    flatTorusPeriodCoordinates L (flatTorusProjection L z) = flatTorusCoordinateHom L z := rfl

#print axioms flatTorusLattice_membership_iff
#print axioms flatTorusLattice_is_literal_integer_span
#print axioms flatTorusProjection_eq_iff
#print axioms flatTorusProjection_open_quotient
#print axioms flatTorusCoordinateHom_open_quotient
#print axioms flatTorusPeriodCoordinates_projection

end CannasHarness.Ch17ActualFlatComplexTorus
