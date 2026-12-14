import CannasHarness.Chapter29LiteralBookFaceIntegralIntersection
import CannasHarness.Chapter29LiteralBookQuotientLattice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section

open Set Function Module
namespace CannasHarness.Chapter29LiteralBookAdditivePeriodKernel

open CannasHarness.Chapter29LiteralBookMarkActiveSlot
open CannasHarness.Chapter29LiteralBookCanonicalActiveLattice
open CannasHarness.Chapter29LiteralBookQuotientLattice
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookFaceIntegralIntersection

variable {K F : Type}
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) → ℝ)

local notation "L" => literalBookCanonicalLattice normal bound rows q
local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "Qz" => literalBookFaceQuotient normal bound rows q
local notation "Qr" => ((K → ℝ) ⧸ W)
local notation "C" => literalBookPeriodCast K
local notation "ρ" => literalBookRealFacePeriodization normal bound rows q

/-- The same integral quotient already defined from the actual book
rows maps into the original real quotient by actual casting. -/
def literalBookIntegralFaceIntoReal : Qz →+ Qr :=
  QuotientAddGroup.lift (L).toAddSubgroup (((W).mkQ.toAddMonoidHom).comp C) <| by
    intro z hz
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (literalBookFaceIntegral_mem_imp_real normal bound rows q hz)

local notation "ι" => literalBookIntegralFaceIntoReal normal bound rows q

theorem literalBookIntegralFaceIntoReal_mkQ (z : K → ℤ) :
    ι ((L).mkQ z) = (W).mkQ (C z) := rfl

theorem literalBookIntegralFaceIntoReal_range_eq_kernel : (ι).range = (ρ).ker := by
  rw [literalBookRealFacePeriodization_kernel_eq]
  ext t
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨z,rfl⟩ := (L).mkQ_surjective v
    exact ⟨z,hv⟩
  · rintro ⟨z,hz⟩
    exact ⟨(L).mkQ z,hz⟩

variable [Fintype K]
variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hIdx : ∀ i, idx i ∈ rows)
  (hRow : ∀ i, B (Sum.inl i) = normal (idx i))
  (hActive : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hCover : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

include B hIdx hRow hActive hCover in
theorem literalBookIntegralFaceIntoReal_injective : Injective ι := by
  intro a b hab
  obtain ⟨x,rfl⟩ := (L).mkQ_surjective a
  obtain ⟨y,rfl⟩ := (L).mkQ_surjective b
  apply (Submodule.Quotient.eq (L)).mpr
  apply (literalBookFaceIntegral_mem_iff_real normal bound rows q B idx hIdx hRow hActive hCover _).mpr
  apply (Submodule.Quotient.mk_eq_zero (W)).mp
  change (W).mkQ (C (x-y)) = 0
  rw [map_sub,map_sub,sub_eq_zero]
  exact hab

include B hIdx hRow hActive hCover in
/-- For the original full signed mark the genuine embedded kernel of
the additive period-one quotient map is identified with the same
integer quotient, not just isomorphic abstractly to a free group. -/
def literalBookAdditivePeriodKernelEquiv : Qz ≃+ (ρ).ker := by
  let f : Qz →+ (ρ).ker := (ι).codRestrict (ρ).ker (fun z => by
    rw [← literalBookIntegralFaceIntoReal_range_eq_kernel]
    exact ⟨z,rfl⟩)
  apply AddEquiv.ofBijective f
  constructor
  · intro x y h
    exact literalBookIntegralFaceIntoReal_injective normal bound rows q B idx hIdx hRow hActive hCover
      (congrArg (fun z : (ρ).ker => z.val) h)
  · rintro ⟨z,hz⟩
    have hz' : z ∈ (ι).range := by
      rw [literalBookIntegralFaceIntoReal_range_eq_kernel]
      exact hz
    obtain ⟨y,hy⟩ := hz'
    exact ⟨y,Subtype.ext hy⟩

local notation "E" => literalBookAdditivePeriodKernelEquiv normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookAdditivePeriodKernelEquiv_actual_value (z : Qz) :
    (E z).val = ι z := rfl

theorem literalBookAdditivePeriodKernelEquiv_actual_period (z : K → ℤ) :
    (E ((L).mkQ z)).val = (W).mkQ (C z) := rfl

#print axioms literalBookIntegralFaceIntoReal_mkQ
#print axioms literalBookIntegralFaceIntoReal_range_eq_kernel
#print axioms literalBookIntegralFaceIntoReal_injective
#print axioms literalBookAdditivePeriodKernelEquiv_actual_value
#print axioms literalBookAdditivePeriodKernelEquiv_actual_period
end CannasHarness.Chapter29LiteralBookAdditivePeriodKernel
