import CannasHarness.Chapter30ActualFiniteIsotropyNeighborhood
import CannasHarness.Chapter30ActualPhaseImageLevelOrbitQuotient

/-! On an actual finite-isotropy neighborhood, the ambient action
relates two of its points exactly when the smaller stabilizer does.
The open quotient patch therefore has the genuine quotient topology
of that actual invariant neighborhood, not an imposed topology. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1950000
noncomputable section
open Set Function Topology TopologicalSpace
namespace CannasHarness.Smooth.Ch30ActualLiteralSliceIsotropy
open Ch30ActualLiteralImageLevelOrbitQuotient

variable {H X Y : Type*} [Group H] [TopologicalSpace X] [TopologicalSpace Y] [MulAction H X]
variable {x : X}

@[reducible]
def actualIsotropyNeighborhoodAction (U : ActualFiniteIsotropyNeighborhood H x) :
    MulAction (MulAction.stabilizer H x) U.carrier where
  smul a u := ⟨a.val•u.val,(U.invariant a u.val).mpr u.property⟩
  one_smul u := Subtype.ext (one_smul H u.val)
  mul_smul a b u := Subtype.ext (mul_smul a.val b.val u.val)

theorem actual_isotropy_neighborhood_orbits_iff
    (U : ActualFiniteIsotropyNeighborhood H x) (u v : U.carrier) :
    letI := actualIsotropyNeighborhoodAction U
    u.val∈MulAction.orbit H v.val ↔ u∈MulAction.orbit (MulAction.stabilizer H x) v := by
  letI := actualIsotropyNeighborhoodAction U
  constructor
  · rintro ⟨a,ha⟩
    have h : a∈MulAction.stabilizer H x := by
      by_contra hn
      exact Set.disjoint_left.mp (U.disjoint_translate a hn)
        ⟨v.val,v.property,ha⟩ u.property
    exact ⟨⟨a,h⟩,Subtype.ext ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨a.val,congrArg Subtype.val ha⟩

def ActualFiniteIsotropyOrbitPatch
    (H : Type*) [Group H] [MulAction H X] (a : X→Y) (x : X) : Prop :=
  ∃ U : ActualFiniteIsotropyNeighborhood H x,
    letI := actualIsotropyNeighborhoodAction U
    ∃ O : Opens Y,
      (O:Set Y)=Set.range (fun u : U.carrier=>a u.val) ∧ a x∈O ∧
      ∃ e : ActualNativeOrbitQuotient (MulAction.stabilizer H x) U.carrier ≃ₜ O,
        (∀ u : U.carrier,
          (e (actualNativeOrbitClass (G:=MulAction.stabilizer H x) u)).val=a u.val) ∧
        ∀ (u : U.carrier) (y : O),y.val=a u.val →
          e.symm y=actualNativeOrbitClass (G:=MulAction.stabilizer H x) u

section Homeo
variable [Finite H] [T2Space X] [ContinuousConstSMul H X]

theorem actual_finite_isotropy_orbit_patch
    (E : Y≃ₜActualNativeOrbitQuotient H X) (x : X) :
    ActualFiniteIsotropyOrbitPatch H (fun y : X=>E.symm (actualNativeOrbitClass (G:=H) y)) x := by
  obtain ⟨U,_⟩ := exists_actual_finite_isotropy_neighborhood_within (H:=H) x ⊤ (by trivial)
  let K := MulAction.stabilizer H x
  letI := actualIsotropyNeighborhoodAction U
  let a : X→Y := fun y=>E.symm (actualNativeOrbitClass (G:=H) y)
  let f : U.carrier→Y := a∘Subtype.val
  have hA : IsOpenQuotientMap (actualNativeOrbitClass (G:=H) : X→ActualNativeOrbitQuotient H X) :=
    MulAction.isOpenQuotientMap_quotientMk
  have hfo : IsOpenMap f := E.symm.isOpenMap.comp (hA.isOpenMap.comp U.carrier.isOpen.isOpenMap_subtype_val)
  have hfc : Continuous f := E.symm.continuous.comp (hA.continuous.comp continuous_subtype_val)
  let O : Opens Y := ⟨range f,hfo.isOpen_range⟩
  have hMem (u : U.carrier) : f u∈O := mem_range_self u
  let b : U.carrier→O := fun u=>⟨f u,hMem u⟩
  let q : U.carrier→ActualNativeOrbitQuotient K U.carrier := actualNativeOrbitClass (G:=K)
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have hb : IsOpenQuotientMap b := by
    refine ⟨?_,hfc.subtype_mk hMem,hfo.subtype_mk hMem⟩
    rintro ⟨y,hy⟩
    obtain ⟨u,hu⟩ := hy
    exact ⟨u,Subtype.ext hu⟩
  have hSame (u v : U.carrier) : q u=q v ↔ b u=b v := by
    refine (actual_native_orbit_class_eq_iff (G:=K) u v).trans ?_
    refine (actual_isotropy_neighborhood_orbits_iff U u v).symm.trans ?_
    refine (actual_native_orbit_class_eq_iff (G:=H) u.val v.val).symm.trans ?_
    exact ⟨fun h=>Subtype.ext (congrArg E.symm h),
      fun h=>E.symm.injective (congrArg (fun y : O=>y.val) h)⟩
  obtain ⟨e,he,he'⟩ := actual_same_fiber_quotient_homeomorph q b hq hb.isQuotientMap hSame
  refine ⟨U,O,rfl,hMem ⟨x,U.center_mem⟩,e,fun u=>congrArg (fun y : O=>y.val) (he u),?_⟩
  intro u y hy
  have hyb : y=b u := Subtype.ext hy
  exact (congrArg e.symm hyb).trans (he' u)
end Homeo

#print axioms actual_isotropy_neighborhood_orbits_iff
#print axioms actual_finite_isotropy_orbit_patch
end CannasHarness.Smooth.Ch30ActualLiteralSliceIsotropy
