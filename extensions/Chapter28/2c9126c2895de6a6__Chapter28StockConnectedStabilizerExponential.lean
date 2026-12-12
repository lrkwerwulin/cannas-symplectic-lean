import CannasHarness.Chapter27ActualCirclePeriodizationSubgroup
import CannasHarness.Chapter27ClosedSubgroupQuotientDiscrete
import Mathlib.Topology.Algebra.OpenSubgroup

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
namespace CannasHarness.Chapter28StockConnectedStabilizerExponential
open CannasHarness.Smooth.Ch27ClosedLiftLattice
variable {I : Type} [Fintype I]

/-- Exponentiate the true real line space of the actual full lift. -/
def stockLineSpaceExponential (H : Subgroup (I→Circle)) : Subgroup (I→Circle) where
  carrier := actualTorusPeriodization '' (fullRealLineSpace (actualTorusClosedLift H) : Set (I→ℝ))
  one_mem' := ⟨0,Submodule.zero_mem _,actualTorusPeriodization_zero⟩
  mul_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y, Submodule.add_mem _ hx hy,actualTorusPeriodization_add x y⟩
  inv_mem' := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x,Submodule.neg_mem _ hx,actualTorusPeriodization_neg x⟩

theorem stockLineSpaceExponential_le (H : Subgroup (I→Circle)) :
    stockLineSpaceExponential H≤H := by
  rintro _ ⟨x,hx,rfl⟩
  exact full_real_line_space_subset (actualTorusClosedLift H) hx

/-- In an actual open neighborhood of 0 the original whole lift agrees
with its full-line part. Discreteness is derived in the true quotient. -/
theorem stockClosedLift_exists_open_zero_line_neighborhood (H : Subgroup (I→Circle))
    (hH : IsClosed (H : Set (I→Circle))) :
    ∃ U : Set (I→ℝ), IsOpen U ∧ 0∈U ∧
      ∀ x∈U, x∈actualTorusClosedLift H → x∈fullRealLineSpace (actualTorusClosedLift H) := by
  let A := actualTorusClosedLift H
  let P := fullRealLineSpace A
  let B := quotientFullLineImage A
  letI : DiscreteTopology B :=
    (actual_full_line_quotient_closed_discrete A (actual_torus_lift_closed H hH)).2
  have hopen : IsOpen ({(0:B)} : Set B) := isOpen_discrete _
  obtain ⟨O,hO,hOp⟩ := isOpen_induced_iff.mp hopen
  have h0 : (0 : (I→ℝ)⧸P)∈O := by
    have hh : (0:B) ∈ (Subtype.val : B→((I→ℝ)⧸P)) ⁻¹' O := by
      rw [hOp]
      exact mem_singleton _
    exact hh
  refine ⟨P.mkQ ⁻¹' O,hO.preimage P.continuous_mkQ,?_,?_⟩
  · change P.mkQ 0∈O
    rw [map_zero]
    exact h0
  · intro x hx hA
    have hQ : P.mkQ x∈B := ⟨x,hA,rfl⟩
    let b : B := ⟨P.mkQ x,hQ⟩
    have hb : b∈(Subtype.val : B→((I→ℝ)⧸P)) ⁻¹' O := hx
    have he : b=0 := mem_singleton_iff.mp (hOp ▸ hb)
    have hq : P.mkQ x=0 := congrArg Subtype.val he
    exact (Submodule.Quotient.mk_eq_zero P).mp hq

/-- The true exponential subgroup is open in the original closed torus
subgroup, not just in a separately given abstract copy. -/
theorem stockLineSpaceExponential_open_in (H : Subgroup (I→Circle))
    (hH : IsClosed (H : Set (I→Circle))) :
    IsOpen (((stockLineSpaceExponential H).comap H.subtype) : Set H) := by
  obtain ⟨U,hU,h0,hgen⟩ := stockClosedLift_exists_open_zero_line_neighborhood H hH
  let K := (stockLineSpaceExponential H).comap H.subtype
  let V := (Subtype.val : H→(I→Circle)) ⁻¹' (actualTorusPeriodization '' U)
  have hV : IsOpen V := (actualTorusPeriodization_open U hU).preimage continuous_subtype_val
  have h1 : (1:H)∈V := ⟨0,h0,actualTorusPeriodization_zero⟩
  have hVK : V⊆(K : Set H) := by
    rintro x ⟨u,hu,hx⟩
    have hA : u∈actualTorusClosedLift H := by
      change actualTorusPeriodization u∈H
      rw [hx]
      exact x.property
    exact ⟨u,hgen u hu hA,hx⟩
  exact K.isOpen_of_mem_nhds (g:=1) (Filter.mem_of_superset (hV.mem_nhds h1) hVK)

/-- For a closed connected subgroup of the marked stock torus the group
itself is exactly the original period-one exponential of its real
full-line lift. No density or extra parametrization is substituted. -/
theorem stockConnectedStabilizer_eq_line_exponential (H : Subgroup (I→Circle))
    (hH : IsClosed (H : Set (I→Circle))) (hConn : IsConnected (H : Set (I→Circle))) :
    H=stockLineSpaceExponential H := by
  letI : ConnectedSpace H := isConnected_iff_connectedSpace.mp hConn
  let K := (stockLineSpaceExponential H).comap H.subtype
  have hKO : IsOpen (K : Set H) := stockLineSpaceExponential_open_in H hH
  have hAll : (K : Set H)=univ :=
    IsClopen.eq_univ ⟨K.isClosed_of_isOpen hKO,hKO⟩ ⟨1,K.one_mem⟩
  refine le_antisymm ?_ (stockLineSpaceExponential_le H)
  intro x hx
  have hh : (⟨x,hx⟩:H)∈(K : Set H) := hAll.symm ▸ mem_univ _
  exact hh

end CannasHarness.Chapter28StockConnectedStabilizerExponential
