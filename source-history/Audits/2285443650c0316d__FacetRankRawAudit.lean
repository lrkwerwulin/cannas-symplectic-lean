import CannasHarness.Chapter28ActualFacetRankPresentation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open Set Module Topology
namespace CannasHarness.FacetRankRawAudit.Raw
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28StrictSelectedFacet
open CannasHarness.Chapter28CompactHalfspaceNormalRank
open CannasHarness.Chapter28ActualFacetRankPresentation
variable {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Fintype I]
  (L : I→V→L[ℝ]ℝ) (c : I→ℝ) (P : Set V)
  (hEq : P={x : V | ∀i,L i x≤c i}) (hP : IsCompact P) (q : V) (hq : q∈interior P)
local notation "A" => actualFacetRankPresentation L c P hEq hP q hq
example : Nonempty (ActualIrredundantHalfspaceSelection L c P) :=
  exists_actual_irredundant_halfspace_selection L c P hEq
example : Nonempty (ActualFacetRankPresentation L c P) :=
  exists_actual_facet_rank_presentation L c P hEq hP ⟨q,hq⟩
example : P=selectedHalfspaceCarrier L c (A).selection.indices := (A).selection.carrier
example (i : I) (hi : i∈(A).selection.indices) : ∃y : V,
    (∀j∈(A).selection.indices,j≠i→L j y≤c j) ∧ c i<L i y := (A).selection.independent_violation i hi
example (i : I) (hi : i∈(A).selection.indices) : (selectedGlobalFacet L c P i).Nonempty := (A).facet_nonempty i hi
example (i : I) (hi : i∈(A).selection.indices) : IsExposed ℝ P (selectedGlobalFacet L c P i) := (A).facet_exposed i hi
example (i : I) (hi : i∈(A).selection.indices) :
    IsExtreme ℝ P (selectedGlobalFacet L c P i) := ((A).facet_exposed i hi).isExtreme
example (i : I) (hi : i∈(A).selection.indices) : Convex ℝ (selectedGlobalFacet L c P i) := (A).facet_convex i hi
example (i : I) (hi : i∈(A).selection.indices) : IsCompact (selectedGlobalFacet L c P i) :=
  ((A).facet_exposed i hi).isCompact hP
example (i : I) (hi : i∈(A).selection.indices) :
    Module.finrank ℝ (vectorSpan ℝ (selectedGlobalFacet L c P i))+1=Module.finrank ℝ V :=
  (A).facet_codimension_one i hi
example : Function.Injective (fun i : (A).selection.indices ↦ selectedGlobalFacet L c P i.val) := (A).distinct_facets
example (i : I) (hi : i∈(A).selection.indices) : ∃p : V,p∈selectedGlobalFacet L c P i ∧
    (∀j∈(A).selection.indices,j≠i→L j p<c j) ∧ ∃r : ℝ,0<r ∧
      selectedGlobalFacet L c P i∩Metric.ball p r={x : V | L i x=c i}∩Metric.ball p r := (A).strict_facet_germs i hi
example : Function.Surjective (actualSelectedRealNormalSum L c P (A).selection) := (A).real_normal_onto
example : Function.Injective (actualSelectedNormalReadout L c P (A).selection) :=
  actual_selected_normal_readout_injective L c P (A).selection hP ⟨q,interior_subset hq⟩
example : Module.finrank ℝ V≤(A).selection.indices.card :=
  actual_selected_normal_rank_bound L c P (A).selection hP ⟨q,interior_subset hq⟩
example (i : I) (hi : i∈(A).selection.indices) : L i≠0 :=
  actual_selected_normal_ne_zero_of_feasible L c P (A).selection q (interior_subset hq) i hi
example : ∀i∈(A).selection.indices,L i q<c i :=
  actual_interior_point_strict_on_selected L c P (A).selection q hq
example (v : V) (hv : ∀i∈(A).selection.indices,L i v=0) : v=0 :=
  actual_selected_normal_common_kernel L c P (A).selection hP ⟨q,interior_subset hq⟩ v hv
example (g : Module.Dual ℝ V) : ∃a : (A).selection.indices→ℝ,
    (∑i,a i•(L i.val).toLinearMap)=g := (A).real_normal_onto g
end CannasHarness.FacetRankRawAudit.Raw

namespace CannasHarness.FacetRankRawAudit.ExplicitInputs
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28StrictSelectedFacet
open CannasHarness.Chapter28CompactHalfspaceNormalRank
variable {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I]
  (L : I→V→L[ℝ]ℝ) (c : I→ℝ) (P : Set V) (S : ActualIrredundantHalfspaceSelection L c P)
  (q : V) (hStrict : ∀i∈S.indices,L i q<c i)
example (i : I) (hi : i∈S.indices) : ∃p : V,p∈selectedGlobalFacet L c P i ∧
    ∀j∈S.indices,j≠i→L j p<c j := exists_actual_selected_facet_point L c P S q hStrict i hi
example (i : I) (p : V) (hp : p∈selectedGlobalFacet L c P i)
    (hOther : ∀j∈S.indices,j≠i→L j p<c j) :
    vectorSpan ℝ (selectedGlobalFacet L c P i)=(L i).toLinearMap.ker :=
  actual_selected_facet_vectorSpan_kernel L c P S i p hp hOther
example (f : Module.Dual ℝ (S.indices→ℝ)) :
    (actualSelectedNormalReadout L c P S).toLinearMap.dualMap f=
      actualSelectedRealNormalSum L c P S (fun i ↦ f ((Pi.basisFun ℝ S.indices) i)) :=
  actual_selected_dual_readout_is_normal_sum L c P S f
end CannasHarness.FacetRankRawAudit.ExplicitInputs

namespace CannasHarness.FacetRankRawAudit.Integral
open CannasHarness.Chapter28SelectedIntegralKernel
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (s : Finset I)
example (z : s→ℤ) : (actualSelectedIntegralNormalMap Gamma normal s z).val=
    ∑i,(z i : ℝ)•(normal i.val).val := actualSelectedIntegralNormalMap_ambient_value Gamma normal s z
example (k : ℤ) (hk : k≠0) (z : s→ℤ)
    (hz : k•z∈(actualSelectedIntegralNormalMap Gamma normal s).ker) :
    z∈(actualSelectedIntegralNormalMap Gamma normal s).ker := actual_selected_integral_kernel_saturated Gamma normal s k hk z hz
example (z : s→ℤ) (hz : (-3 : ℤ)•z∈(actualSelectedIntegralNormalMap Gamma normal s).ker) :
    z∈(actualSelectedIntegralNormalMap Gamma normal s).ker :=
  actual_selected_integral_kernel_saturated Gamma normal s (-3) (by norm_num) z hz
example (q : (s→ℤ) ⧸ (actualSelectedIntegralNormalMap Gamma normal s).ker)
    (k : ℤ) (hk : k≠0) (h : k•q=0) : q=0 :=
  actual_selected_integral_kernel_quotient_torsion_free Gamma normal s q k hk h
end CannasHarness.FacetRankRawAudit.Integral

namespace CannasHarness.FacetRankRawAudit.Calibration
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28StrictSelectedFacet
open CannasHarness.Chapter28ActualFacetRankPresentation
def originalWithZeroNormal (i : Fin 3) : ℝ→L[ℝ]ℝ :=
  if i=0 then 0 else if i=1 then -(ContinuousLinearMap.id ℝ ℝ) else ContinuousLinearMap.id ℝ ℝ
def originalWithZeroBound (i : Fin 3) : ℝ := if i=0 then 1 else if i=1 then 0 else 1
theorem originalWithZero_carrier : Icc (0 : ℝ) 1=
    {x : ℝ | ∀i,originalWithZeroNormal i x≤originalWithZeroBound i} := by
  ext x
  constructor
  · intro hx i
    fin_cases i
    · norm_num [originalWithZeroNormal,originalWithZeroBound]
    · change -x≤0
      linarith [hx.1]
    · change x≤1
      exact hx.2
  · intro hx
    have h1 := hx 1
    have h2 := hx 2
    simpa [originalWithZeroNormal,originalWithZeroBound] using And.intro h1 h2
example : Nonempty (ActualFacetRankPresentation originalWithZeroNormal originalWithZeroBound (Icc (0 : ℝ) 1)) :=
  ⟨actualFacetRankPresentation originalWithZeroNormal originalWithZeroBound (Icc 0 1)
    originalWithZero_carrier isCompact_Icc (1/2) (by rw [interior_Icc];norm_num)⟩
example : ¬(0 : Fin 3)∈(actualIrredundantHalfspaceSelection originalWithZeroNormal originalWithZeroBound
    (Icc (0 : ℝ) 1) originalWithZero_carrier).indices := by
  intro h
  have hNZ := actual_selected_normal_ne_zero_of_feasible originalWithZeroNormal originalWithZeroBound
    (Icc (0 : ℝ) 1) (actualIrredundantHalfspaceSelection originalWithZeroNormal originalWithZeroBound (Icc 0 1) originalWithZero_carrier)
    0 (by norm_num) 0 h
  exact hNZ (by simp [originalWithZeroNormal])
-- Full REAL rank does not justify integral surjectivity.
example : Function.Surjective (fun x : ℝ ↦ 2*x) := by intro y;exact ⟨y/2,by ring⟩
example : ¬Function.Surjective (fun x : ℤ ↦ 2*x) := by intro h;obtain ⟨x,hx⟩ := h 1;change 2*x=1 at hx;omega
example : Function.Injective (fun x : ℤ ↦ 2*x) := by intro x y h;change 2*x=2*y at h;omega
end CannasHarness.FacetRankRawAudit.Calibration

-- ALL_NEW_AUDITS
#print axioms CannasHarness.Chapter28ActualFacetRankPresentation.exists_actual_facet_rank_presentation
#print axioms CannasHarness.Chapter28CompactHalfspaceNormalRank.actual_selected_normal_common_kernel
#print axioms CannasHarness.Chapter28CompactHalfspaceNormalRank.actual_selected_normal_readout_injective
#print axioms CannasHarness.Chapter28CompactHalfspaceNormalRank.actual_selected_dual_readout_is_normal_sum
#print axioms CannasHarness.Chapter28CompactHalfspaceNormalRank.actual_selected_real_normal_sum_surjective
#print axioms CannasHarness.Chapter28CompactHalfspaceNormalRank.actual_selected_normal_rank_bound
#print axioms CannasHarness.Chapter28MinimalHalfspaceSelection.exists_actual_irredundant_halfspace_selection
#print axioms CannasHarness.Chapter28SelectedIntegralKernel.actualSelectedIntegralNormalMap_ambient_value
#print axioms CannasHarness.Chapter28SelectedIntegralKernel.actual_selected_integral_kernel_saturated
#print axioms CannasHarness.Chapter28SelectedIntegralKernel.actual_selected_integral_kernel_quotient_torsion_free
#print axioms CannasHarness.Chapter28StrictSelectedFacet.exists_actual_selected_facet_point
#print axioms CannasHarness.Chapter28StrictSelectedFacet.actual_selected_normal_ne_zero
#print axioms CannasHarness.Chapter28StrictSelectedFacet.actual_selected_facet_exposed
#print axioms CannasHarness.Chapter28StrictSelectedFacet.actual_selected_facet_hyperplane_germ
#print axioms CannasHarness.Chapter28StrictSelectedFacet.actual_selected_facet_vectorSpan_kernel
#print axioms CannasHarness.Chapter28StrictSelectedFacet.actual_selected_facets_injective
#print axioms CannasHarness.Chapter28StrictSelectedFacet.actual_selected_normal_ne_zero_of_feasible
#print axioms CannasHarness.Chapter28StrictSelectedFacet.actual_interior_point_strict_on_selected
#print axioms CannasHarness.Chapter28StrictSelectedFacet.actual_selected_facet_dimension
#print axioms CannasHarness.Chapter28ActualFacetRankPresentation.ActualFacetRankPresentation
#print axioms CannasHarness.Chapter28ActualFacetRankPresentation.ActualFacetRankPresentation.mk
#print axioms CannasHarness.Chapter28ActualFacetRankPresentation.actualFacetRankPresentation
#print axioms CannasHarness.Chapter28CompactHalfspaceNormalRank.actualSelectedNormalReadout
#print axioms CannasHarness.Chapter28CompactHalfspaceNormalRank.actualSelectedRealNormalSum
#print axioms CannasHarness.Chapter28MinimalHalfspaceSelection.selectedHalfspaceCarrier
#print axioms CannasHarness.Chapter28MinimalHalfspaceSelection.ActualIrredundantHalfspaceSelection
#print axioms CannasHarness.Chapter28MinimalHalfspaceSelection.ActualIrredundantHalfspaceSelection.mk
#print axioms CannasHarness.Chapter28MinimalHalfspaceSelection.actualIrredundantHalfspaceSelection
#print axioms CannasHarness.Chapter28SelectedIntegralKernel.actualSelectedIntegralNormalMap
#print axioms CannasHarness.Chapter28StrictSelectedFacet.selectedGlobalFacet
#print axioms CannasHarness.Chapter28ActualFacetRankPresentation.ActualFacetRankPresentation.selection
#print axioms CannasHarness.Chapter28ActualFacetRankPresentation.ActualFacetRankPresentation.facet_nonempty
#print axioms CannasHarness.Chapter28ActualFacetRankPresentation.ActualFacetRankPresentation.facet_exposed
#print axioms CannasHarness.Chapter28ActualFacetRankPresentation.ActualFacetRankPresentation.facet_convex
#print axioms CannasHarness.Chapter28ActualFacetRankPresentation.ActualFacetRankPresentation.facet_codimension_one
#print axioms CannasHarness.Chapter28ActualFacetRankPresentation.ActualFacetRankPresentation.distinct_facets
#print axioms CannasHarness.Chapter28ActualFacetRankPresentation.ActualFacetRankPresentation.strict_facet_germs
#print axioms CannasHarness.Chapter28ActualFacetRankPresentation.ActualFacetRankPresentation.real_normal_onto
#print axioms CannasHarness.Chapter28MinimalHalfspaceSelection.ActualIrredundantHalfspaceSelection.indices
#print axioms CannasHarness.Chapter28MinimalHalfspaceSelection.ActualIrredundantHalfspaceSelection.carrier
#print axioms CannasHarness.Chapter28MinimalHalfspaceSelection.ActualIrredundantHalfspaceSelection.independent_violation
#print axioms CannasHarness.FacetRankRawAudit.Calibration.originalWithZeroNormal
#print axioms CannasHarness.FacetRankRawAudit.Calibration.originalWithZeroBound
#print axioms CannasHarness.FacetRankRawAudit.Calibration.originalWithZero_carrier
