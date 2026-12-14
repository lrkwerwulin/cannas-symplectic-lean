import CannasHarness.Chapter29LiteralBookRealQuotientComplement
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.Int

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section

open Set Function Module Topology
namespace CannasHarness.Chapter29LiteralBookDiscretePeriodKernel

open CannasHarness.Chapter29LiteralBookCanonicalActiveLattice
open CannasHarness.Chapter29LiteralBookQuotientLattice
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookAdditivePeriodKernel
open CannasHarness.Chapter29LiteralBookRealQuotientComplement

variable {K F : Type} [Fintype K]
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) → ℝ)

local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "Qr" => ((K → ℝ) ⧸ W)
local notation "ρ" => literalBookRealFacePeriodization normal bound rows q
local notation "ιZ" => literalBookIntegralFaceIntoReal normal bound rows q

variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hIdx : ∀ i, idx i ∈ rows)
  (hRow : ∀ i, B (Sum.inl i) = normal (idx i))
  (hActive : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hCover : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

local notation "P" => literalBookRealComplementReadout normal bound rows q B idx hIdx hRow hActive hCover
local notation "D" => literalBookRealComplementVector B
local notation "E" => literalBookRealQuotientComplementEquiv normal bound rows q B idx hIdx hRow hActive hCover
local notation "EB" => literalBookMarkQuotientEquiv normal bound rows q B idx hIdx hRow hActive hCover

/-- The exact original complement coordinates and inverse are
continuous for the already existing native quotient topology. -/
def literalBookRealQuotientComplementContinuousEquiv : Qr ≃L[ℝ] (J → ℝ) := by
  refine { toLinearEquiv := E, continuous_toFun := ?_, continuous_invFun := ?_ }
  · apply (W).isQuotientMap_mkQ.continuous_iff.mpr
    have h : (E : Qr → (J → ℝ)) ∘ (W).mkQ = P :=
      funext (literalBookRealQuotientComplementEquiv_mkQ normal bound rows q B idx hIdx hRow hActive hCover)
    change Continuous ((E : Qr → (J → ℝ)) ∘ (W).mkQ)
    rw [h]
    exact (P).continuous_of_finiteDimensional
  · have h : ((E).symm : (J → ℝ) → Qr) = (W).mkQ ∘ D :=
      funext (literalBookRealQuotientComplementEquiv_symm normal bound rows q B idx hIdx hRow hActive hCover)
    change Continuous ((E).symm : (J → ℝ) → Qr)
    rw [h]
    exact (W).continuous_mkQ.comp (D).continuous_of_finiteDimensional

local notation "EH" => literalBookRealQuotientComplementContinuousEquiv normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookRealQuotientComplementContinuousEquiv_mkQ (x : K → ℝ) :
    EH ((W).mkQ x) = P x := rfl

theorem literalBookRealQuotientComplementContinuousEquiv_symm (v : J → ℝ) :
    (EH).symm v = (W).mkQ (D v) := rfl

/-- It is precisely the ACTUAL period subgroup that becomes the
ordinary integer grid, under the genuine original complement map. -/
theorem literalBookAdditivePeriodKernel_actual_coordinate_image :
    (EH : Qr → (J → ℝ)) '' ((ρ).ker : Set Qr) =
      range (literalBookPeriodCast J : (J → ℤ) → (J → ℝ)) := by
  ext y
  change y ∈ (E : Qr → (J → ℝ)) '' ((ρ).ker : Set Qr) ↔ y ∈ _
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [← literalBookIntegralFaceIntoReal_range_eq_kernel] at hx
    obtain ⟨z,rfl⟩ := hx
    exact ⟨EB z,(literalBookRealQuotientComplementEquiv_integral normal bound rows q B idx hIdx hRow hActive hCover z).symm⟩
  · rintro ⟨v,rfl⟩
    let z := (EB).symm v
    refine ⟨ιZ z,?_,?_⟩
    · rw [← literalBookIntegralFaceIntoReal_range_eq_kernel]
      exact ⟨z,rfl⟩
    · rw [literalBookRealQuotientComplementEquiv_integral]
      change literalBookPeriodCast J (EB ((EB).symm v)) = literalBookPeriodCast J v
      rw [(EB).apply_symm_apply]

include B hIdx hRow hActive hCover in
/-- Apply the stock closed embedding of the integers coordinatewise.
No general discrete-subgroup theorem is reproved. -/
theorem literalBookAdditivePeriodKernel_closed_discrete :
    IsClosed ((ρ).ker : Set Qr) ∧ DiscreteTopology (ρ).ker := by
  let e := (EH).toHomeomorph
  have he : e '' ((ρ).ker : Set Qr) = range (literalBookPeriodCast J : (J → ℤ) → (J → ℝ)) :=
    literalBookAdditivePeriodKernel_actual_coordinate_image normal bound rows q B idx hIdx hRow hActive hCover
  have hInt : IsClosedEmbedding (literalBookPeriodCast J : (J → ℤ) → (J → ℝ)) :=
    IsClosedEmbedding.piMap (fun _ : J => Int.isClosedEmbedding_coe_real)
  constructor
  · have hp := Set.preimage_image_eq ((ρ).ker : Set Qr) e.injective
    rw [he] at hp
    exact hp ▸ hInt.isClosed_range.preimage e.continuous
  · letI : DiscreteTopology (range (literalBookPeriodCast J : (J → ℤ) → (J → ℝ))) :=
      hInt.isEmbedding.toHomeomorph.discreteTopology
    exact (((e.image ((ρ).ker : Set Qr)).trans (Homeomorph.setCongr he)).symm).discreteTopology

#print axioms literalBookRealQuotientComplementContinuousEquiv_mkQ
#print axioms literalBookRealQuotientComplementContinuousEquiv_symm
#print axioms literalBookAdditivePeriodKernel_actual_coordinate_image
#print axioms literalBookAdditivePeriodKernel_closed_discrete
end CannasHarness.Chapter29LiteralBookDiscretePeriodKernel
