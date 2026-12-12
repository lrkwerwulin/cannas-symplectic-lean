import CannasHarness.Chapter29ActualPrimitiveFacetPresentation

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Module
open scoped BigOperators
namespace RawActualPrimitiveFacetPresentation
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation

local notation "Dual₁" => ((Unit→ℝ)→L[ℝ]ℝ)

private def row (i:Bool) : Unit→ℤ := fun _↦if i then 1 else -1
private def bound (i:Bool) : ℝ := if i then 2 else 1
private def scalar (r:ℝ) : Dual₁ := r•ContinuousLinearMap.proj ()
private def closedTranslatedInterval : Set Dual₁ :=
  finiteHalfspacePolytope (realRow ∘ row) bound Finset.univ

private theorem scalar_reads (r:ℝ)(i:Bool) :
    scalar r (realRow (row i))=r*(if i then 1 else -1) := by
  cases i <;> simp [scalar,realRow,row,smul_eq_mul]

private theorem realWitness (i:Bool) :
    ∃ y:Dual₁,bound i<y (realRow (row i)) ∧
      ∀j:Bool,j≠i→y (realRow (row j))≤bound j := by
  cases i
  · refine ⟨scalar (-2),by rw [scalar_reads]; norm_num [bound],?_⟩
    intro j hj
    cases j
    · exact (hj rfl).elim
    · rw [scalar_reads]
      norm_num [bound]
  · refine ⟨scalar 3,by rw [scalar_reads]; norm_num [bound],?_⟩
    intro j hj
    cases j
    · rw [scalar_reads]
      norm_num [bound]
    · exact (hj rfl).elim

private def stockPresentation (e:Bool≃Bool) :
    ActualPrimitiveFacetPresentation Unit Bool closedTranslatedInterval where
  indices := Finset.univ
  rows := row∘e
  bounds := bound∘e
  carrier := by
    ext y
    constructor
    · intro h i _
      exact h (e i) (Finset.mem_univ _)
    · intro h i _
      have h' := h (e.symm i) (Finset.mem_univ _)
      change y (realRow (row (e (e.symm i))))≤bound (e (e.symm i)) at h'
      rw [e.apply_symm_apply] at h'
      exact h'
  witness := by
    intro i _
    obtain ⟨y,hi,hN⟩ := realWitness (e i)
    refine ⟨y,hi,?_⟩
    intro j _ hj
    exact hN (e j) (fun h↦hj (e.injective h))
  unitReadout := by
    intro i _
    refine ⟨row (e i),?_⟩
    have hi : ∀k:Unit,row (e i) k*row (e i) k=1 := by
      intro k
      cases e i <;> norm_num [row]
    simp only [Function.comp_apply,hi,Finset.sum_const,Finset.card_univ,Fintype.card_unit,nsmul_eq_mul,Nat.cast_one,one_mul]

/-- The literal translated interval [-1,2] has exactly matching
primitive normal-height pairs under two different row orderings. -/
theorem raw_translated_interval_exact_facet_list :
    let A := stockPresentation (Equiv.refl Bool)
    let B := stockPresentation (Equiv.swap false true)
    ∃ e:↥A.indices≃↥B.indices,∀i,actualPrimitiveFacetNormalBound A i=actualPrimitiveFacetNormalBound B (e i) := by
  change ∃ e:↥(stockPresentation (Equiv.refl Bool)).indices≃↥(stockPresentation (Equiv.swap false true)).indices,
    ∀i,actualPrimitiveFacetNormalBound (stockPresentation (Equiv.refl Bool)) i=
      actualPrimitiveFacetNormalBound (stockPresentation (Equiv.swap false true)) (e i)
  refine actualPrimitiveFacetPresentations_exact_reindex (stockPresentation (Equiv.refl Bool))
    (stockPresentation (Equiv.swap false true)) 0 ?_
  intro i _
  change (0:ℝ)<bound i
  cases i <;> norm_num [bound]

/-- A two-times rescaled row really lacks the required integral
unit readout; the theorem does not silently identify nonprimitive rows. -/
theorem raw_doubled_row_not_unit_readout :
    ¬HasUnitReadout (fun _:Unit↦(2:ℤ)) := by
  rintro ⟨d,hd⟩
  have h : (2:ℤ)*d ()=1 := by simpa using hd
  omega

end RawActualPrimitiveFacetPresentation

#print axioms CannasHarness.Chapter29ActualIrredundantFacetRays.actualIrredundantFacet_has_single_active_point
#print axioms CannasHarness.Chapter29ActualIrredundantFacetRays.actualIrredundantFacet_has_matching_positive_row
#print axioms CannasHarness.Chapter29ActualIrredundantFacetRays.actualEquivalentFiniteFacets_share_strict_points
#print axioms CannasHarness.Chapter29ActualPrimitiveFacetPresentation.actualPrimitiveRows_positive_real_scale_is_one
#print axioms CannasHarness.Chapter29ActualPrimitiveFacetPresentation.actualPrimitiveFacet_normal_ne_zero
#print axioms CannasHarness.Chapter29ActualPrimitiveFacetPresentation.actualPrimitiveFacetNormalBound_injective
#print axioms CannasHarness.Chapter29ActualPrimitiveFacetPresentation.actualPrimitiveFacet_matches_row
#print axioms CannasHarness.Chapter29ActualPrimitiveFacetPresentation.actualPrimitiveFacetPresentations_exact_reindex
#print axioms RawActualPrimitiveFacetPresentation.raw_translated_interval_exact_facet_list
#print axioms RawActualPrimitiveFacetPresentation.raw_doubled_row_not_unit_readout

