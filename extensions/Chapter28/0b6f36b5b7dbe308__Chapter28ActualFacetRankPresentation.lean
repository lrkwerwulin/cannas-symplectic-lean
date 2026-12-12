import CannasHarness.Chapter28StrictSelectedFacet
import CannasHarness.Chapter28CompactHalfspaceNormalRank
import CannasHarness.Chapter28SelectedIntegralKernel

/-! Raw finite-H full-dimensional compact input: actually construct
an irredundant presentation by distinct exposed codimension-one faces,
strict facet points/ambient germs and the literal full-real-rank map.
This is not a general toric realization or all-face classification. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
noncomputable section
open Set Module Topology
namespace CannasHarness.Chapter28ActualFacetRankPresentation
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28StrictSelectedFacet
open CannasHarness.Chapter28CompactHalfspaceNormalRank
variable {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype I]

structure ActualFacetRankPresentation (L : I→V→L[ℝ]ℝ) (c : I→ℝ) (P : Set V) where
  selection : ActualIrredundantHalfspaceSelection L c P
  facet_nonempty : ∀i∈selection.indices,(selectedGlobalFacet L c P i).Nonempty
  facet_exposed : ∀i∈selection.indices,IsExposed ℝ P (selectedGlobalFacet L c P i)
  facet_convex : ∀i∈selection.indices,Convex ℝ (selectedGlobalFacet L c P i)
  facet_codimension_one : ∀i∈selection.indices,
    Module.finrank ℝ (vectorSpan ℝ (selectedGlobalFacet L c P i))+1=Module.finrank ℝ V
  distinct_facets : Function.Injective (fun i : selection.indices ↦ selectedGlobalFacet L c P i.val)
  strict_facet_germs : ∀i∈selection.indices,∃p : V,p∈selectedGlobalFacet L c P i ∧
    (∀j∈selection.indices,j≠i→L j p<c j) ∧ ∃r : ℝ,0<r ∧
      selectedGlobalFacet L c P i∩Metric.ball p r={x : V | L i x=c i}∩Metric.ball p r
  real_normal_onto : Function.Surjective (actualSelectedRealNormalSum L c P selection)

/-- All facet/rank data are produced INTERNALLY from a given finite
H-carrier, compactness and an actual interior point. No irredundancy,
facet point, hyperplane germ, facet rank or normal-map rank is input. -/
def actualFacetRankPresentation (L : I→V→L[ℝ]ℝ) (c : I→ℝ) (P : Set V)
    (hEq : P={x : V | ∀i,L i x≤c i}) (hP : IsCompact P)
    (q : V) (hq : q∈interior P) : ActualFacetRankPresentation L c P := by
  have hConv : Convex ℝ P := by
    rw [hEq]
    intro x hx y hy a b ha hb hab i
    simp only [map_add,map_smul,smul_eq_mul]
    have h1 := mul_nonneg ha (sub_nonneg.mpr (hx i))
    have h2 := mul_nonneg hb (sub_nonneg.mpr (hy i))
    have he : a*c i+b*c i=c i := by rw [← add_mul,hab,one_mul]
    nlinarith
  let S := actualIrredundantHalfspaceSelection L c P hEq
  have hStrict := actual_interior_point_strict_on_selected L c P S q hq
  refine {selection := S
          facet_nonempty := ?_
          facet_exposed := actual_selected_facet_exposed L c P S
          facet_convex := fun i hi ↦ (actual_selected_facet_exposed L c P S i hi).convex hConv
          facet_codimension_one := actual_selected_facet_dimension L c P S q hStrict
          distinct_facets := actual_selected_facets_injective L c P S q hStrict
          strict_facet_germs := ?_
          real_normal_onto := actual_selected_real_normal_sum_surjective L c P S hP ⟨q,interior_subset hq⟩}
  · intro i hi
    obtain ⟨p,hp,_⟩ := exists_actual_selected_facet_point L c P S q hStrict i hi
    exact ⟨p,hp⟩
  · intro i hi
    obtain ⟨p,hp,hOther⟩ := exists_actual_selected_facet_point L c P S q hStrict i hi
    exact ⟨p,hp,hOther,actual_selected_facet_hyperplane_germ L c P S i p hOther⟩

theorem exists_actual_facet_rank_presentation (L : I→V→L[ℝ]ℝ) (c : I→ℝ) (P : Set V)
    (hEq : P={x : V | ∀i,L i x≤c i}) (hP : IsCompact P)
    (hne : (interior P).Nonempty) : Nonempty (ActualFacetRankPresentation L c P) := by
  obtain ⟨q,hq⟩ := hne
  exact ⟨actualFacetRankPresentation L c P hEq hP q hq⟩

end CannasHarness.Chapter28ActualFacetRankPresentation
