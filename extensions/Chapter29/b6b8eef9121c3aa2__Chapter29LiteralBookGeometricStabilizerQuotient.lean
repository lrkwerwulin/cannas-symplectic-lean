import CannasHarness.Chapter29LiteralBookGeometricActiveStabilizer

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1700000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookGeometricStabilizerQuotient
open CannasHarness.Chapter29LiteralBookMarkActiveSlot
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookAddCircleGeometricPeriod
open CannasHarness.Chapter29LiteralBookGeometricActiveStabilizer

variable {K F : Type}
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) → ℝ)

local notation "Qt" => literalBookAdditiveFaceQuotient normal bound rows q
local notation "A" => literalBookMarkActiveLabel normal bound rows q
local notation "H" => literalBookActivePhaseSubgroup normal bound rows q
local notation "m" => QuotientAddGroup.mk' H
local notation "Gₐ" => bookGeometricUnitProductHomeo A
local notation "Gₖ" => bookGeometricUnitProductHomeo K
local notation "M" => literalBookGeometricStabilizerMap normal bound rows q
local notation "fₐ" => literalBookActiveAddPhase normal bound rows q

/-- This canonical projection is defined before choosing either
integral mark. Its source is the actual geometric ambient torus. -/
def literalBookGeometricFaceProjection : (K → BookUnitPhase) → Qt := m ∘ (Gₖ).symm

local notation "p" => literalBookGeometricFaceProjection normal bound rows q

theorem literalBookGeometricFaceProjection_real (x : K → ℝ) :
    p (fun k => bookSpherePeriodPhase (x k)) = literalBookAmbientToFacePhase normal bound rows q x := by
  rw [← bookGeometricUnitProductHomeo_real x]
  change m ((Gₖ).symm (Gₖ (literalBookStockPeriod K x))) = _
  rw [(Gₖ).symm_apply_apply]
  rfl

theorem literalBookGeometricFaceProjection_isOpenQuotientMap : IsOpenQuotientMap p :=
  (QuotientAddGroup.isOpenQuotientMap_mk (N := H)).comp
    ⟨(Gₖ).symm.surjective,(Gₖ).symm.continuous,(Gₖ).symm.isOpenMap⟩

theorem literalBookGeometricFaceProjection_zero_iff (v : K → BookUnitPhase) :
    p v = 0 ↔ v ∈ range M := by
  change (((Gₖ).symm v : K → BookAddCircle) : Qt) = 0 ↔ v ∈ range M
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨Gₐ a,?_⟩
    change Gₖ (fₐ ((Gₐ).symm (Gₐ a))) = v
    rw [(Gₐ).symm_apply_apply,ha,(Gₖ).apply_symm_apply]
  · rintro ⟨a,rfl⟩
    change (Gₖ).symm (Gₖ (fₐ ((Gₐ).symm a))) ∈ H
    rw [(Gₖ).symm_apply_apply]
    exact ⟨(Gₐ).symm a,rfl⟩

/-- Exact orbit fibres, expressed by multiplication by the literal
active-row monomial on the same complex phases, with no mark. -/
theorem literalBookGeometricFaceProjection_eq_iff (u v : K → BookUnitPhase) :
    p u = p v ↔
      ∃ a : A → BookUnitPhase, ∀ k : K, (v k).val = (M a k).val * (u k).val := by
  let x := (Gₖ).symm u
  let y := (Gₖ).symm v
  have hu : Gₖ x = u := (Gₖ).apply_symm_apply u
  have hv : Gₖ y = v := (Gₖ).apply_symm_apply v
  change m x = m y ↔ _
  constructor
  · intro he
    have hz : m (y-x) = 0 := by rw [map_sub,← he,sub_self]
    obtain ⟨a,ha⟩ := (QuotientAddGroup.eq_zero_iff (N := H) (y-x)).mp hz
    have hy : fₐ a + x = y := by rw [ha,sub_add_cancel]
    refine ⟨Gₐ a,fun k => ?_⟩
    have hm : M (Gₐ a) = Gₖ (fₐ a) := by
      change Gₖ (fₐ ((Gₐ).symm (Gₐ a))) = _
      rw [(Gₐ).symm_apply_apply]
    rw [hm,← hu,← hv,← hy]
    exact literalBookAddCircleGeometricHomeo_add_val (fₐ a k) (x k)
  · rintro ⟨a, ha⟩
    have hy : y = fₐ ((Gₐ).symm a) + x := by
      apply (Gₖ).injective
      funext k
      apply Subtype.ext
      rw [hv]
      change (v k).val =
        (literalBookAddCircleGeometricHomeo (fₐ ((Gₐ).symm a) k + x k)).val
      rw [literalBookAddCircleGeometricHomeo_add_val]
      exact (ha k).trans (congrArg ((M a k).val * ·)
        (congrArg (fun z : K → BookUnitPhase => (z k).val) hu.symm))
    have hz : m (fₐ ((Gₐ).symm a)) = 0 :=
      (QuotientAddGroup.eq_zero_iff (N := H) _).mpr ⟨(Gₐ).symm a,rfl⟩
    rw [hy,map_add,hz,zero_add]

def literalBookGeometricOrbitSetoid : Setoid (K → BookUnitPhase) := Setoid.ker p

abbrev literalBookGeometricOrbitQuotient : Type :=
  Quotient (literalBookGeometricOrbitSetoid normal bound rows q)

local notation "Qᴳ" => literalBookGeometricOrbitQuotient normal bound rows q
local notation "S" => literalBookGeometricOrbitSetoid normal bound rows q

def literalBookGeometricOrbitClass (u : K → BookUnitPhase) : Qᴳ := Quotient.mk S u

local notation "c" => literalBookGeometricOrbitClass normal bound rows q

theorem literalBookGeometricOrbitQuotient_eq_iff (u v : K → BookUnitPhase) :
    c u = c v ↔
      ∃ a : A → BookUnitPhase, ∀ k : K, (v k).val = (M a k).val * (u k).val := by
  refine ⟨fun h => (literalBookGeometricFaceProjection_eq_iff normal bound rows q u v).mp
    (@Quotient.exact _ S u v h),fun h => @Quotient.sound _ S u v
      ((literalBookGeometricFaceProjection_eq_iff normal bound rows q u v).mpr h)⟩

/-- The true quotient by geometric monomial orbits, with its quotient
topology, is the identical previously used additive face quotient. -/
def literalBookGeometricOrbitQuotientHomeo : Qᴳ ≃ₜ Qt := by
  let f : Qᴳ → Qt := Quotient.lift p (fun _ _ h => h)
  have hf : Bijective f := by
    constructor
    · intro a b h
      obtain ⟨x,rfl⟩ := Quotient.exists_rep a
      obtain ⟨y,rfl⟩ := Quotient.exists_rep b
      exact @Quotient.sound _ S x y h
    · intro b
      obtain ⟨x,hx⟩ := (literalBookGeometricFaceProjection_isOpenQuotientMap normal bound rows q).surjective b
      exact ⟨c x,hx⟩
  let e : Qᴳ ≃ Qt := Equiv.ofBijective f hf
  apply e.toHomeomorph
  intro V
  have hQ : IsQuotientMap (@Quotient.mk' (K → BookUnitPhase) S) := isQuotientMap_quotient_mk'
  have hP := (literalBookGeometricFaceProjection_isOpenQuotientMap normal bound rows q).isQuotientMap
  exact (hQ.isOpen_preimage (s := e ⁻¹' V)).symm.trans (hP.isOpen_preimage (s := V))

theorem literalBookGeometricOrbitQuotientHomeo_mk (u : K → BookUnitPhase) :
    literalBookGeometricOrbitQuotientHomeo normal bound rows q (c u) = p u := rfl

#print axioms literalBookGeometricFaceProjection_real
#print axioms literalBookGeometricFaceProjection_isOpenQuotientMap
#print axioms literalBookGeometricFaceProjection_zero_iff
#print axioms literalBookGeometricFaceProjection_eq_iff
#print axioms literalBookGeometricOrbitQuotient_eq_iff
#print axioms literalBookGeometricOrbitQuotientHomeo
#print axioms literalBookGeometricOrbitQuotientHomeo_mk
end CannasHarness.Chapter29LiteralBookGeometricStabilizerQuotient
