import CannasHarness.Chapter29ActualFacetOriginalRankZeroAndEmptyEffective

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
namespace RawActualFacetOriginalResidualEffectiveness
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetOriginalResidualMomentDescends
open CannasHarness.Chapter29ActualFacetOriginalResidualTorusDescends
open CannasHarness.Chapter29ActualFacetPositiveStrictInterior
open CannasHarness.Chapter29ActualFacetOriginalResidualEffective
open CannasHarness.Chapter29ActualFacetOriginalRankZeroAndEmptyEffective

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "T" => (K → Circle)
local notation "Z" => facetLevel A
local notation "Q" => Quotient (facetOrbitRel A)
local notation "π" => (Quotient.mk (facetOrbitRel A) : Z → Q)
local notation "μ" => facetActualResidualMoment A hP
local notation "Ares" => facetActualResidualRotation A hP hInt
local notation "Act" => facetActualResidualMulAction A hP hInt

include hP hInt in
theorem raw_same_P_has_strict_interior_point (hNe : P.Nonempty) :
    ∃ q ∈ interior P, ∀ i : ↥A.indices, q (realRow (A.rows i.val)) < A.bounds i.val := by
  obtain ⟨q,hq⟩ := facetStrictPhysicalInterior_nonempty A hP hInt hNe
  exact ⟨q,facetStrictPhysicalInterior_subset_interior A hq,hq⟩

include hInt in
theorem raw_original_positive_real_level_over_interior (hNe : P.Nonempty) :
    ∃ q ∈ interior P, ∃ z : Z, μ (π z) = q ∧
      ∀ i : ↥A.indices, 0 < (z.val i).re ∧ (z.val i).im = 0 :=
  facetActualInteriorPositiveLevelPoint_exists A hP hInt hNe

theorem raw_actual_residual_at_nonzero_point (z : Z) (hz : ∀ i : ↥A.indices, z.val i ≠ 0) (t : T) :
    letI := Act
    t • π z = π z ↔ t = 1 :=
  facetActualResidualRotation_at_nonzero_eq_self_iff A hP hInt z hz t

theorem raw_every_global_action_kernel_element_is_one (hNe : P.Nonempty) (t : T) :
    letI := Act
    (∀ q : Q, t • q = q) → t = 1 :=
  facetActualResidualRotation_effective A hP hInt hNe t

theorem raw_actual_action_faithful_exact_iff :
    letI := Act
    FaithfulSMul T Q ↔ P.Nonempty :=
  facetActualResidualMulAction_faithful_iff A hP hInt

theorem raw_actual_empty_polytope_not_faithful (he : P = ∅) :
    letI := Act
    ¬ FaithfulSMul T Q := by
  letI := Act
  intro hf
  obtain ⟨q,hq⟩ := (facetActualResidualMulAction_faithful_iff A hP hInt).mp hf
  exact ((congrArg (fun E : Set V ↦ q ∈ E) he).mp hq).elim

theorem raw_original_rank_zero_no_facets_one_covector (hK : IsEmpty K) :
    A.indices = ∅ ∧ P = ({0} : Set V) :=
  ⟨facetOriginalRankZero_indices_empty A hK,facetOriginalRankZero_carrier_singleton A hK⟩

include hP in
theorem raw_original_rank_zero_action_and_quotient_singleton (hK : IsEmpty K) :
    Subsingleton T ∧ (Nonempty Q ∧ Subsingleton Q) :=
  ⟨facetOriginalRankZero_torus_subsingleton hK,facetOriginalRankZero_quotient_unique A hP hK⟩

#print axioms raw_same_P_has_strict_interior_point
#print axioms raw_original_positive_real_level_over_interior
#print axioms raw_actual_residual_at_nonzero_point
#print axioms raw_every_global_action_kernel_element_is_one
#print axioms raw_actual_action_faithful_exact_iff
#print axioms raw_actual_empty_polytope_not_faithful
#print axioms raw_original_rank_zero_no_facets_one_covector
#print axioms raw_original_rank_zero_action_and_quotient_singleton
end RawActualFacetOriginalResidualEffectiveness
