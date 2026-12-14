import CannasHarness.Chapter29LiteralBookMarkActiveSlot
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.Instances.AddCircle.Defs

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section

open Set Function Module
open scoped BigOperators
namespace CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient

open CannasHarness.Chapter29LiteralBookMarkActiveSlot

/-- The ambient author torus in period-one additive coordinates. -/
abbrev BookAddCircle := AddCircle (1 : ℝ)

def literalBookStockPeriod (K : Type) : (K → ℝ) →+ (K → BookAddCircle) where
  toFun x k := (x k : BookAddCircle)
  map_zero' := rfl
  map_add' _ _ := rfl

def literalBookPeriodCast (K : Type) : (K → ℤ) →+ (K → ℝ) where
  toFun z k := (z k : ℝ)
  map_zero' := by
    funext k
    exact Int.cast_zero
  map_add' x y := by
    funext k
    exact Int.cast_add (x k) (y k)

theorem literalBookStockPeriod_surjective (K : Type) : Surjective (literalBookStockPeriod K) := by
  intro v
  have h : ∀ k, ∃ t : ℝ, (t : BookAddCircle) = v k :=
    fun k => QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) (v k)
  choose x hx using h
  exact ⟨x,funext hx⟩

theorem literalBookStockPeriod_cast_zero {K : Type} (z : K → ℤ) :
    literalBookStockPeriod K (literalBookPeriodCast K z) = 0 := by
  funext k
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨z k,by
    change (z k) • (1 : ℝ) = (z k : ℝ)
    simp [zsmul_eq_mul]⟩

theorem literalBookStockPeriod_zero_iff {K : Type} (x : K → ℝ) :
    literalBookStockPeriod K x = 0 ↔ ∃ z : K → ℤ, x = literalBookPeriodCast K z := by
  constructor
  · intro hx
    have h : ∀ k, ∃ m : ℤ, (m : ℝ) = x k := by
      intro k
      have hk : (x k : BookAddCircle) = 0 := congrFun hx k
      obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hk
      exact ⟨m,by simpa [zsmul_eq_mul] using hm⟩
    choose z hz using h
    exact ⟨z,funext (fun k => (hz k).symm)⟩
  · rintro ⟨z,rfl⟩
    exact literalBookStockPeriod_cast_zero z

variable {K F : Type}
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) → ℝ)

local notation "A" => literalBookMarkActiveLabel normal bound rows q
local notation "P" => literalBookStockPeriod K
local notation "C" => literalBookPeriodCast K

/-- The real combination of the same literal signed tight rows. -/
def literalBookActiveRealMap : (A → ℝ) →ₗ[ℝ] (K → ℝ) := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  exact {
    toFun := fun u => ∑ a : A, u a • (fun k : K ↦ (normal a.val.val k : ℝ))
    map_add' := by
      intro u v
      simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' := by
      intro m u
      simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum,smul_smul,smul_eq_mul] }

local notation "Breal" => literalBookActiveRealMap normal bound rows q

theorem literalBookActiveRealMap_apply (u : A → ℝ) :
    letI : Fintype A := Fintype.ofFinite A
    Breal u = ∑ a : A, u a • (fun k : K ↦ (normal a.val.val k : ℝ)) := rfl

abbrev literalBookActiveRealSpace : Submodule ℝ (K → ℝ) := (Breal).range
local notation "W" => literalBookActiveRealSpace normal bound rows q

/-- Additive phase map built directly from the same original signed
row coefficients. Negative weights are genuine integer multiples. -/
def literalBookActiveAddPhase : (A → BookAddCircle) →+ (K → BookAddCircle) := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  exact {
    toFun := fun u k => ∑ a : A, normal a.val.val k • u a
    map_zero' := by
      funext k
      simp
    map_add' := by
      intro u v
      funext k
      simp only [Pi.add_apply,zsmul_add,Finset.sum_add_distrib] }

local notation "Bphase" => literalBookActiveAddPhase normal bound rows q

theorem literalBookActiveAddPhase_apply (u : A → BookAddCircle) (k : K) :
    letI : Fintype A := Fintype.ofFinite A
    Bphase u k = ∑ a : A, normal a.val.val k • u a := rfl

abbrev literalBookActivePhaseSubgroup : AddSubgroup (K → BookAddCircle) := (Bphase).range
local notation "H" => literalBookActivePhaseSubgroup normal bound rows q

theorem literalBookActivePhase_period (u : A → ℝ) :
    P (Breal u) = Bphase (literalBookStockPeriod A u) := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  funext k
  rw [literalBookActiveAddPhase_apply,literalBookActiveRealMap_apply]
  let f := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  change f ((∑ a : A, u a • (fun k : K ↦ (normal a.val.val k : ℝ))) k) =
    ∑ a : A, normal a.val.val k • f (u a)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum]
  exact Finset.sum_congr rfl (fun a _ => by
    rw [mul_comm]
    simpa only [zsmul_eq_mul] using map_zsmul f (normal a.val.val k) (u a))

theorem literalBookActivePhase_range_eq_period_image :
    (H : Set (K → BookAddCircle)) = P '' (W : Set (K → ℝ)) := by
  ext z
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨u,rfl⟩ := literalBookStockPeriod_surjective A v
    exact ⟨Breal u,⟨u,rfl⟩,
      literalBookActivePhase_period normal bound rows q u⟩
  · rintro ⟨x,⟨u,rfl⟩,rfl⟩
    exact ⟨literalBookStockPeriod A u,(literalBookActivePhase_period normal bound rows q u).symm⟩

/-- Actual additive torus quotient by the image of the original active
circle coordinates, not by a prescribed or substituted lattice. -/
abbrev literalBookAdditiveFaceQuotient : Type := (K → BookAddCircle) ⧸ H
local notation "Q" => literalBookAdditiveFaceQuotient normal bound rows q

def literalBookAmbientToFacePhase : (K → ℝ) →+ Q :=
  (QuotientAddGroup.mk' H).comp P

local notation "p" => literalBookAmbientToFacePhase normal bound rows q

theorem literalBookAmbientToFacePhase_surjective : Surjective p :=
  (QuotientAddGroup.mk'_surjective H).comp (literalBookStockPeriod_surjective K)

/-- The actual ambient kernel consists exactly of a real active
combination plus a full integral ambient period. -/
theorem literalBookAmbientToFacePhase_zero_iff (x : K → ℝ) :
    p x = 0 ↔ ∃ u : A → ℝ, ∃ z : K → ℤ, x = Breal u + C z := by
  constructor
  · intro hx
    have hm : P x ∈ (H : Set (K → BookAddCircle)) := (QuotientAddGroup.eq_zero_iff _).mp hx
    rw [literalBookActivePhase_range_eq_period_image] at hm
    obtain ⟨_,⟨u,rfl⟩,hu⟩ := hm
    have hh : P (x - Breal u) = 0 := by rw [map_sub,hu,sub_self]
    obtain ⟨z,hz⟩ := (literalBookStockPeriod_zero_iff _).mp hh
    exact ⟨u,z,by rw [← hz,add_comm,sub_add_cancel]⟩
  · rintro ⟨u,z,rfl⟩
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    change P (Breal u + C z) ∈ H
    rw [map_add,literalBookStockPeriod_cast_zero,add_zero,literalBookActivePhase_period]
    exact ⟨literalBookStockPeriod A u,rfl⟩

/-- The genuine additive real-quotient map to the same phase quotient. -/
def literalBookRealFacePeriodization : ((K → ℝ) ⧸ W) →+ Q :=
  QuotientAddGroup.lift (W).toAddSubgroup p <| by
    rintro _ ⟨u,rfl⟩
    exact (literalBookAmbientToFacePhase_zero_iff normal bound rows q _).mpr
      ⟨u,0,by rw [map_zero,add_zero]⟩

local notation "ρ" => literalBookRealFacePeriodization normal bound rows q

theorem literalBookRealFacePeriodization_mkQ (x : K → ℝ) :
    ρ ((W).mkQ x) = p x := rfl

theorem literalBookRealFacePeriodization_surjective : Surjective ρ := by
  intro t
  obtain ⟨x,rfl⟩ := literalBookAmbientToFacePhase_surjective normal bound rows q t
  exact ⟨(W).mkQ x,rfl⟩

/-- No independent lattice premise: this is the image of actual
ambient integral periods in the literal real quotient. -/
theorem literalBookRealFacePeriodization_kernel_eq :
    (ρ).ker = (((W).mkQ.toAddMonoidHom).comp C).range := by
  ext t
  obtain ⟨x,rfl⟩ := (W).mkQ_surjective t
  constructor
  · intro ht
    have hx : p x = 0 := ht
    obtain ⟨u,z,e⟩ := (literalBookAmbientToFacePhase_zero_iff normal bound rows q x).mp hx
    refine ⟨z,?_⟩
    change (W).mkQ (C z) = (W).mkQ x
    have hu : (W).mkQ (Breal u) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨u,rfl⟩
    rw [e,map_add,hu,zero_add]
  · rintro ⟨z,e⟩
    change (W).mkQ (C z) = (W).mkQ x at e
    change ρ ((W).mkQ x) = 0
    rw [← e,literalBookRealFacePeriodization_mkQ,literalBookAmbientToFacePhase_zero_iff]
    exact ⟨0,z,by rw [map_zero,zero_add]⟩

#print axioms literalBookStockPeriod_zero_iff
#print axioms literalBookActivePhase_period
#print axioms literalBookActivePhase_range_eq_period_image
#print axioms literalBookAmbientToFacePhase_surjective
#print axioms literalBookAmbientToFacePhase_zero_iff
#print axioms literalBookRealFacePeriodization_mkQ
#print axioms literalBookRealFacePeriodization_surjective
#print axioms literalBookRealFacePeriodization_kernel_eq
end CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
