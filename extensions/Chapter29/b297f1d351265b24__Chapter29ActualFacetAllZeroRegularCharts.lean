import CannasHarness.Chapter29ActualFacetVertexActiveIndependence
import CannasHarness.Chapter29ActualFacetZeroPhysicalReadout

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped ContDiff
namespace CannasHarness.Chapter29ActualFacetAllZeroRegularCharts
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetNativeZeroJet
open CannasHarness.Chapter29ActualFacetRegularChartTransport
open CannasHarness.Chapter29ActualFacetConstructedRegularChart
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetZeroPhysicalReadout

variable {K I J : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)

local instance allZeroTargetNorm (D : ActualPrimitiveFacetPresentation K I P) :
    NormedAddCommGroup (facetRestrictedMomentTarget D) := inferInstance
local instance allZeroTargetSpace (D : ActualPrimitiveFacetPresentation K I P) :
    NormedSpace ℝ (facetRestrictedMomentTarget D) := inferInstance

local notation "V" => ((K → ℝ) →L[ℝ] ℝ)

def facetPhysicalSqrtRepresentative (q : V) (i : ↥A.indices) : ℂ :=
  (Real.sqrt (2 * (A.bounds i.val - q (realRow (A.rows i.val)))) : ℂ)

theorem facetPhysicalSqrtRepresentative_graph (q : V) (hq : q ∈ P) :
    facetFeasibleCovectorGraph A (facetPhysicalSqrtRepresentative A q) q := by
  refine ⟨hq,?_⟩
  have hf : q ∈ finiteHalfspacePolytope (realRow ∘ A.rows) A.bounds A.indices := by
    rw [← A.carrier]
    exact hq
  intro i
  have hfi : q (realRow (A.rows i.val)) ≤ A.bounds i.val := hf i.val i.property
  change Complex.normSq (Real.sqrt (2 * (A.bounds i.val -
    q (realRow (A.rows i.val)))) : ℂ) = _
  rw [Complex.normSq_ofReal,Real.mul_self_sqrt (by linarith)]

/-- The actual unique readout on the original level has exactly the
original compact carrier as its range; actual feasible radii supply
a representative of every physical value. -/
theorem facetPhysicalMomentAtZero_range (hP : IsCompact P) :
    range (facetPhysicalMomentAtZero A) = P := by
  ext q
  constructor
  · rintro ⟨z,rfl⟩
    exact (facetPhysicalMomentAtZero_graph A z).1
  · intro hq
    let x := facetPhysicalSqrtRepresentative A q
    have hX := facetPhysicalSqrtRepresentative_graph A q hq
    let z : facetLevel A := ⟨x,facetFeasibleGraph_native_zero A x q hX⟩
    exact ⟨z,facetPhysicalMomentAtZero_eq_of_graph A hP z q hX⟩

theorem facetPhysicalMomentAtZero_phase (hP : IsCompact P) (z : facetLevel A) (g : ↥A.indices → Circle) :
    facetPhysicalMomentAtZero A (facetLevelRotation A g z) = facetPhysicalMomentAtZero A z := by
  let q := facetPhysicalMomentAtZero A z
  have hQ := facetPhysicalMomentAtZero_graph A z
  apply facetPhysicalMomentAtZero_eq_of_graph A hP
  refine ⟨hQ.1,?_⟩
  intro i
  change Complex.normSq (facetRotation A g z.val i) = _
  rw [facetRotation_normSq]
  exact hQ.2 i

/-- Every point of the literal actual native zero is regular. The only
polytope hypotheses are global compactness and actual full active
independence at true extreme vertices; no regularity or moment
representative is given per point. -/
theorem facetAllNativeZeroJet_onto (hP : IsCompact P) (hV : FacetVertexActiveIndependent A)
    (z : facetLevel A) : Surjective (facetRestrictedMomentJet A z.val) := by
  let q := facetPhysicalMomentAtZero A z
  have hQ := facetPhysicalMomentAtZero_graph A z
  exact facetRestrictedMomentJet_onto_of_physical_active A z.val q hQ
    (facetPhysicalActive_independent_of_vertexIndependent A hP hV q hQ.1)

theorem facetAllNativeZero_fderiv_onto (hP : IsCompact P) (hV : FacetVertexActiveIndependent A)
    (x : ↥A.indices → ℂ) (hx : facetRestrictedMoment A x = 0) :
    Surjective (fderiv ℝ (facetRestrictedMoment A) x) := by
  rw [facetRestrictedMoment_fderiv]
  exact facetAllNativeZeroJet_onto A hP hV ⟨x,(facetRestrictedMoment_zero_iff A x).mp hx⟩

/-- An actual regular ambient chart at each point of the unchanged
native zero; the point's moment covector, active-label subfamily and
onto jet were all derived rather than supplied. -/
def facetAllNativeZeroRegularChart (hP : IsCompact P) (hV : FacetVertexActiveIndependent A)
    (z : facetLevel A) : FacetRegularChart A z :=
  facetConstructedRegularChart A z (facetAllNativeZeroJet_onto A hP hV z)

variable (B : ActualPrimitiveFacetPresentation K J P)
  (e : ↥A.indices ≃ ↥B.indices)
  (he : ∀ i, actualPrimitiveFacetNormalBound A i = actualPrimitiveFacetNormalBound B (e i))

theorem facetPhysicalMomentAtZero_relabel (hP : IsCompact P) (z : facetLevel A) :
    facetPhysicalMomentAtZero B (facetLevelHomeomorph A B e he z) = facetPhysicalMomentAtZero A z := by
  apply facetPhysicalMomentAtZero_eq_of_graph B hP
  exact (facetFeasibleCovectorGraph_reindex A B e he z.val _).mp
    (facetPhysicalMomentAtZero_graph A z)

def facetAllNativeZeroRegularChart_pair (hP : IsCompact P) (hV : FacetVertexActiveIndependent A)
    (z : facetLevel A) : FacetRegularChart A z × FacetRegularChart B (facetLevelHomeomorph A B e he z) :=
  facetConstructedRegularChart_pair A z (facetAllNativeZeroJet_onto A hP hV z) B e he

#print axioms facetPhysicalMomentAtZero_range
#print axioms facetPhysicalMomentAtZero_phase
#print axioms facetAllNativeZero_fderiv_onto
#print axioms facetAllNativeZeroRegularChart
#print axioms facetPhysicalMomentAtZero_relabel
#print axioms facetAllNativeZeroRegularChart_pair
end CannasHarness.Chapter29ActualFacetAllZeroRegularCharts
