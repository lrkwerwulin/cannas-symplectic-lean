import CannasHarness.Chapter29LiteralBookAdditiveComplementTopology

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1050000
noncomputable section

open Set Function Module Topology
open scoped BigOperators
namespace RawChapter29LiteralBookAdditiveQuotientTopology

open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookAdditiveFaceOpenQuotient
open CannasHarness.Chapter29LiteralBookRealQuotientComplement
open CannasHarness.Chapter29LiteralBookDiscretePeriodKernel
open CannasHarness.Chapter29LiteralBookAdditiveComplementTopology

variable {K F : Type} [Fintype K]
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) →L[ℝ] ℝ)
local notation "H" => literalBookActivePhaseSubgroup normal bound rows q
local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "Qr" => ((K → ℝ) ⧸ W)
local notation "Qt" => ((K → AddCircle (1 : ℝ)) ⧸ H)
local notation "ρ" => literalBookRealFacePeriodization normal bound rows q
local notation "Dρ" => (ρ).ker

omit [Fintype K] in
theorem raw_same_actual_real_period_map_continuous_open_and_surjective :
    Continuous (ρ : Qr → Qt) ∧ IsOpenMap (ρ : Qr → Qt) ∧ Surjective ρ := by
  have h := literalBookRealFacePeriodization_isOpenQuotientMap normal bound rows q
  exact ⟨h.continuous,h.isOpenMap,h.surjective⟩

omit [Fintype K] in
theorem raw_exact_topological_additive_quotients_agree_at_every_original_real_vector :
    ∃ e : (Qr ⧸ Dρ) ≃ₜ+ Qt, ∀ x : K → ℝ,
      e (QuotientAddGroup.mk' (Dρ) ((W).mkQ x)) =
        QuotientAddGroup.mk' H (fun k => (x k : AddCircle (1 : ℝ))) :=
  ⟨literalBookRealPeriodQuotientTopologyEquiv normal bound rows q,
    literalBookRealPeriodQuotientTopologyEquiv_original normal bound rows q⟩

variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hi : ∀ i, idx i ∈ rows)
  (hr : ∀ i, B (Sum.inl i) = normal (idx i))
  (ha : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hc : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

local notation "P" => literalBookRealComplementReadout normal bound rows q B idx hi hr ha hc
local notation "σ" => literalBookComplementCoordinatePhase normal bound rows q B idx hi hr ha hc
local notation "T" => literalBookFaceComplementPhaseTopologyEquiv normal bound rows q B idx hi hr ha hc

theorem raw_actual_complement_phase_map_has_same_embedded_period_subgroup :
    (ρ).ker = (σ).ker :=
  literalBookComplementCoordinatePhase_same_kernel normal bound rows q B idx hi hr ha hc

theorem raw_actual_additive_phase_torus_has_original_complement_formulas
    (x : K → ℝ) (v : J → ℝ) :
    T (QuotientAddGroup.mk' H (fun k => (x k : AddCircle (1 : ℝ)))) =
      (fun j => (P x j : AddCircle (1 : ℝ))) ∧
    (T).symm (fun j => (v j : AddCircle (1 : ℝ))) =
      ρ ((W).mkQ (∑ j : J, v j • (fun k : K => (B (Sum.inr j) k : ℝ)))) := by
  constructor
  · exact literalBookFaceComplementPhaseTopologyEquiv_original normal bound rows q B idx hi hr ha hc x
  · exact literalBookFaceComplementPhaseTopologyEquiv_inverse_real normal bound rows q B idx hi hr ha hc v

#print axioms raw_same_actual_real_period_map_continuous_open_and_surjective
#print axioms raw_exact_topological_additive_quotients_agree_at_every_original_real_vector
#print axioms raw_actual_complement_phase_map_has_same_embedded_period_subgroup
#print axioms raw_actual_additive_phase_torus_has_original_complement_formulas
end RawChapter29LiteralBookAdditiveQuotientTopology
