import CannasHarness.Chapter29ActualFacetAllZeroRegularCharts
import CannasHarness.Chapter29ActualFacetCompactOrbitQuotient

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped BigOperators
namespace CannasHarness.Chapter29ActualFacetOriginalResidualMomentDescends
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetZeroPhysicalReadout
open CannasHarness.Chapter29ActualFacetAllZeroRegularCharts
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (hP : IsCompact P)

local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "Z" => facetLevel A
local notation "Q" => facetQuotient A
local notation "π" => facetActualOrbitProject A
local notation "qZ" => facetPhysicalMomentAtZero A

/-- The actual physical covector of a point in the literal original
orbit quotient. The affine radius solution is independent of its
representative, even for arbitrary ambient phase rotation. -/
def facetActualResidualMoment : Q → V :=
  Quotient.lift qZ (by
    intro z w h
    obtain ⟨g,_,he⟩ := (facetOrbitRel_iff A z w).mp h
    rw [← he]
    exact facetPhysicalMomentAtZero_phase A hP w g)

local notation "μ" => facetActualResidualMoment A hP

theorem facetActualResidualMoment_project (z : Z) : μ (π z) = qZ z := rfl

theorem facetActualResidualMoment_comp_project : μ ∘ π = qZ :=
  funext (facetActualResidualMoment_project A hP)

theorem facetActualResidualMoment_project_graph (z : Z) :
    facetFeasibleCovectorGraph A z.val (μ (π z)) :=
  facetPhysicalMomentAtZero_graph A z

theorem facetActualResidualMoment_project_row (z : Z) (i : ↥A.indices) :
    μ (π z) (realRow (A.rows i.val)) = A.bounds i.val - Complex.normSq (z.val i) / 2 := by
  have h := (facetActualResidualMoment_project_graph A hP z).2 i
  linarith

/-- Full pairing of the same physical covector with the actual real normal
map, including the fixed affine term and the negative half-square sign.
This contains no infinitesimal action or Hamiltonian assertion. -/
theorem facetActualResidualMoment_project_realNormal (z : Z) (a : ↥A.indices → ℝ) :
    μ (π z) (facetRealNormalLinear A a) = facetAffineValue A z.val a := by
  change (μ (π z)) (∑ i, a i • realRow (A.rows i.val)) = _
  rw [map_sum,facetAffineValue]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,facetActualResidualMoment_project_row]
  rfl

/-- The physical image is exactly the original P: there is no closure,
interior restriction, coordinate change or added nonemptiness input. -/
theorem facetActualResidualMoment_range : range μ = P := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := Quotient.exists_rep x
    exact (facetActualResidualMoment_project_graph A hP z).1
  · intro hy
    have h : y ∈ range qZ := by rwa [facetPhysicalMomentAtZero_range A hP]
    obtain ⟨z,hz⟩ := h
    exact ⟨π z,(facetActualResidualMoment_project A hP z).trans hz⟩

theorem facetActualResidualMoment_mem (x : Q) : μ x ∈ P := by
  exact (Set.ext_iff.mp (facetActualResidualMoment_range A hP) (μ x)).mp (mem_range_self x)

/-- The literal signed-radius formulas determine the map on the actual
quotient, without imposing feasibility as a second input on a candidate. -/
theorem facetActualResidualMoment_unique (F : Q → V)
    (hF : ∀ (z : Z) (i : ↥A.indices), F (π z) (realRow (A.rows i.val)) =
      A.bounds i.val - Complex.normSq (z.val i) / 2) :
    F = μ := by
  funext x
  obtain ⟨z,rfl⟩ := Quotient.exists_rep x
  change F (π z) = μ (π z)
  have hq : facetFeasibleCovectorGraph A z.val (F (π z)) := by
    constructor
    · apply (Set.ext_iff.mp A.carrier (F (π z))).mpr
      intro i hi
      change F (π z) (realRow (A.rows i)) ≤ A.bounds i
      exact (hF z ⟨i,hi⟩).trans_le (sub_le_self _ (div_nonneg (Complex.normSq_nonneg _) (by norm_num)))
    · intro i
      linarith [hF z i]
  exact ((facetActualResidualMoment_project A hP z).trans
    (facetPhysicalMomentAtZero_eq_of_graph A hP z (F (π z)) hq)).symm

#print axioms facetActualResidualMoment_project
#print axioms facetActualResidualMoment_comp_project
#print axioms facetActualResidualMoment_project_graph
#print axioms facetActualResidualMoment_project_row
#print axioms facetActualResidualMoment_project_realNormal
#print axioms facetActualResidualMoment_range
#print axioms facetActualResidualMoment_mem
#print axioms facetActualResidualMoment_unique
end CannasHarness.Chapter29ActualFacetOriginalResidualMomentDescends
