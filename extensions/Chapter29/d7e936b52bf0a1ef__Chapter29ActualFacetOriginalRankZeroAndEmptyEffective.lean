import CannasHarness.Chapter29ActualFacetOriginalResidualEffective
import Mathlib.Analysis.Complex.Circle

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 550000
noncomputable section

open Set Function
namespace CannasHarness.Chapter29ActualFacetOriginalRankZeroAndEmptyEffective
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetOriginalResidualMomentDescends
open CannasHarness.Chapter29ActualFacetOriginalResidualTorusDescends
open CannasHarness.Chapter29ActualFacetOriginalResidualEffective

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "T" => (K → Circle)
local notation "Z" => facetLevel A
local notation "Q" => facetQuotient A

/-- A genuine primitive integer normal cannot exist in ambient
rank zero, because its required integral unit readout is nonzero. -/
theorem facetOriginalRankZero_indices_empty (hK : IsEmpty K) : A.indices = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact (actualPrimitiveFacet_normal_ne_zero A i hi)
    (funext (fun k ↦ (hK.false k).elim))

include A in
/-- In rank zero the literal feasible polytope is the one zero
covector, not the empty set and not a separately assumed point. -/
theorem facetOriginalRankZero_carrier_singleton (hK : IsEmpty K) : P = {0} := by
  have he := facetOriginalRankZero_indices_empty A hK
  have hP : P = univ := by
    apply eq_univ_of_forall
    intro q
    apply (Set.ext_iff.mp A.carrier q).mpr
    intro i hi
    rw [he] at hi
    exact (Finset.notMem_empty i hi).elim
  have hz (q : V) : q = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    have hu : u = 0 := funext (fun k ↦ (hK.false k).elim)
    simp only [hu,map_zero]
  rw [hP]
  exact (eq_univ_of_forall (fun q : V ↦ show q ∈ ({0} : Set V) from mem_singleton_iff.mpr (hz q))).symm

omit [Fintype K] in
theorem facetOriginalRankZero_torus_subsingleton (hK : IsEmpty K) : Subsingleton T :=
  ⟨fun _ _ ↦ funext fun k ↦ (hK.false k).elim⟩

theorem facetOriginalRankZero_quotient_subsingleton (hK : IsEmpty K) :
    Subsingleton Q := by
  have he := facetOriginalRankZero_indices_empty A hK
  have hI : IsEmpty (↥A.indices) := ⟨fun i ↦ by
    have hi : i.val ∈ (∅ : Finset I) :=
      (congrArg (fun F : Finset I ↦ i.val ∈ F) he).mp i.property
    exact Finset.notMem_empty i.val hi⟩
  refine ⟨fun q r ↦ Quotient.inductionOn₂ q r fun x y ↦ ?_⟩
  have hxy : (x : Z) = y :=
    Subtype.ext (funext fun i ↦ (hI.false i).elim)
  exact congrArg (Quotient.mk (facetOrbitRel A)) hxy

variable (hP : IsCompact P)
local notation "μ" => facetActualResidualMoment A hP

include hP in
theorem facetActualOriginalOrbitQuotient_nonempty_iff : Nonempty Q ↔ P.Nonempty := by
  constructor
  · rintro ⟨q⟩
    exact ⟨μ q,facetActualResidualMoment_mem A hP q⟩
  · rintro ⟨p,hp⟩
    have hr : p ∈ range μ := by rwa [facetActualResidualMoment_range A hP]
    obtain ⟨q,_⟩ := hr
    exact ⟨q⟩

include hP in
theorem facetOriginalRankZero_quotient_unique (hK : IsEmpty K) : Nonempty Q ∧ Subsingleton Q :=
  ⟨(facetActualOriginalOrbitQuotient_nonempty_iff A hP).mpr
      ⟨0,by simp only [facetOriginalRankZero_carrier_singleton A hK,mem_singleton_iff]⟩,
    facetOriginalRankZero_quotient_subsingleton A hK⟩

variable (hInt : FacetVertexActiveIntegerReadouts A)
local notation "Act" => facetActualResidualMulAction A hP hInt

/-- The exact boundary of effectiveness for the actual primitive
presentation. If its carrier were empty, the quotient would be
empty, and the normal-readout condition rules out rank zero there.
The original stock torus would then act vacuously by a nonunit. -/
theorem facetActualResidualMulAction_faithful_iff :
    letI := Act
    FaithfulSMul T Q ↔ P.Nonempty := by
  letI := Act
  constructor
  · intro hf
    by_contra hNe
    have hK : ¬ IsEmpty K := fun hk ↦ hNe ⟨0,by
      simp only [facetOriginalRankZero_carrier_singleton A hk,mem_singleton_iff]⟩
    obtain ⟨k⟩ := not_isEmpty_iff.mp hK
    let g : T := fun _ ↦ Circle.exp Real.pi
    have h : ∀ q : Q, g • q = q := fun q ↦
      (hNe ((facetActualOriginalOrbitQuotient_nonempty_iff A hP).mp ⟨q⟩)).elim
    have hg := (faithfulSMul_iff.mp hf) g h
    exact Circle.exp_pi_ne_one (congrFun hg k)
  · exact facetActualResidualMulAction_faithful A hP hInt

#print axioms facetOriginalRankZero_indices_empty
#print axioms facetOriginalRankZero_carrier_singleton
#print axioms facetOriginalRankZero_torus_subsingleton
#print axioms facetOriginalRankZero_quotient_subsingleton
#print axioms facetActualOriginalOrbitQuotient_nonempty_iff
#print axioms facetOriginalRankZero_quotient_unique
#print axioms facetActualResidualMulAction_faithful_iff
end CannasHarness.Chapter29ActualFacetOriginalRankZeroAndEmptyEffective
