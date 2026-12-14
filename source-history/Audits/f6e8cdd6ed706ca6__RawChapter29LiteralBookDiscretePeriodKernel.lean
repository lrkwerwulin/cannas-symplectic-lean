import CannasHarness.Chapter29LiteralBookDiscretePeriodKernel

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section

open Set Function Module Topology
open scoped BigOperators
namespace RawChapter29LiteralBookDiscretePeriodKernel

open CannasHarness.Chapter29LiteralBookQuotientLattice
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookAdditivePeriodKernel
open CannasHarness.Chapter29LiteralBookRealQuotientComplement
open CannasHarness.Chapter29LiteralBookDiscretePeriodKernel

variable {K F U J : Type} [Fintype K] [Fintype U] [Fintype J]
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) →L[ℝ] ℝ)
local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "Qr" => ((K → ℝ) ⧸ W)
local notation "ρ" => literalBookRealFacePeriodization normal bound rows q
local notation "ιZ" => literalBookIntegralFaceIntoReal normal bound rows q

variable (B : Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hi : ∀ i, idx i ∈ rows)
  (hr : ∀ i, B (Sum.inl i) = normal (idx i))
  (ha : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hc : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

local notation "EH" => literalBookRealQuotientComplementContinuousEquiv normal bound rows q B idx hi hr ha hc
local notation "P" => literalBookRealComplementReadout normal bound rows q B idx hi hr ha hc
local notation "EB" => literalBookMarkQuotientEquiv normal bound rows q B idx hi hr ha hc

theorem raw_native_quotient_topology_and_actual_original_complement_inverse
    (x : K → ℝ) (v : J → ℝ) :
    EH ((W).mkQ x) = P x ∧
      (EH).symm v = (W).mkQ (∑ j : J, v j • (fun k : K => (B (Sum.inr j) k : ℝ))) :=
  ⟨literalBookRealQuotientComplementContinuousEquiv_mkQ normal bound rows q B idx hi hr ha hc x,
    literalBookRealQuotientComplementContinuousEquiv_symm normal bound rows q B idx hi hr ha hc v⟩

theorem raw_actual_integer_period_map_uses_the_same_original_integer_coordinates
    (z : literalBookFaceQuotient normal bound rows q) :
    EH (ιZ z) = fun j : J => (EB z j : ℝ) :=
  literalBookRealQuotientComplementEquiv_integral normal bound rows q B idx hi hr ha hc z

theorem raw_actual_period_membership_iff_complement_integer_coordinates (x : Qr) :
    x ∈ (ρ).ker ↔ ∃ v : J → ℤ, EH x = fun j => (v j : ℝ) := by
  have he := literalBookAdditivePeriodKernel_actual_coordinate_image normal bound rows q B idx hi hr ha hc
  constructor
  · intro hx
    have h : EH x ∈ (EH : Qr → (J → ℝ)) '' ((ρ).ker : Set Qr) := ⟨x,hx,rfl⟩
    rw [he] at h
    obtain ⟨v,hv⟩ := h
    exact ⟨v,hv.symm⟩
  · rintro ⟨v,hv⟩
    have h : EH x ∈ range (literalBookPeriodCast J : (J → ℤ) → (J → ℝ)) := ⟨v,hv.symm⟩
    rw [← he] at h
    obtain ⟨y,hy,e⟩ := h
    exact ((EH).injective e) ▸ hy

include B hi hr ha hc in
theorem raw_closed_and_discrete_on_unchanged_actual_period_subgroup :
    IsClosed ((ρ).ker : Set Qr) ∧ DiscreteTopology (ρ).ker :=
  literalBookAdditivePeriodKernel_closed_discrete normal bound rows q B idx hi hr ha hc

#print axioms raw_native_quotient_topology_and_actual_original_complement_inverse
#print axioms raw_actual_integer_period_map_uses_the_same_original_integer_coordinates
#print axioms raw_actual_period_membership_iff_complement_integer_coordinates
#print axioms raw_closed_and_discrete_on_unchanged_actual_period_subgroup
end RawChapter29LiteralBookDiscretePeriodKernel
