import CannasHarness.Chapter29ActualFacetVertexSmoothTransition
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29ActualFacetVertexAffineRadialReadout
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
open CannasHarness.Chapter29ActualFacetVertexWindowOrbitProduct
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetVertexQuotientImage
open CannasHarness.Chapter29ActualFacetVertexQuotientChart
open CannasHarness.Chapter29ActualFacetVertexQuotientTransition
open CannasHarness.Chapter29ActualFacetVertexSmoothTransition

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)

/-- A true vertex together with the exact full integral dual for its actual
active labels. The atlas will derive enough of these from the original data. -/
structure FacetQuotientVertexMark where
  vertex : (K → ℝ) →L[ℝ] ℝ
  isVertex : vertex ∈ P.extremePoints ℝ
  dual : FacetVertexIntegralDual A vertex

local notation "Mark" => FacetQuotientVertexMark A
local notation "Q" => facetQuotient A
local notation "M₀" => (K → ℂ)

/-- Reindex only: the original actual active labels and the physical period
indices have equal cardinality from the real span and true integral dual. -/
def facetQuotientActiveIndexEquiv (m : Mark) : facetPhysicalActive A m.vertex ≃ K :=
  Fintype.equivOfCardEq (facetVertex_active_card_of_integerReadouts A m.vertex m.isVertex
    (facetIntegralDual_readouts A m.vertex m.dual))

def facetQuotientComplexCoordinates (m : Mark) :
    (facetPhysicalActive A m.vertex → ℂ) ≃L[ℝ] M₀ :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : K ↦ ℂ) (facetQuotientActiveIndexEquiv A m)

local notation "L" => facetQuotientComplexCoordinates A

theorem facetQuotientComplexCoordinates_apply (m : Mark) (u : facetPhysicalActive A m.vertex → ℂ) (k : K) :
    L m u k = u ((facetQuotientActiveIndexEquiv A m).symm k) := by
  change Equiv.piCongrLeft (fun _ : K ↦ ℂ) (facetQuotientActiveIndexEquiv A m) u k = _
  simp only [Equiv.piCongrLeft_apply,eq_rec_constant]

local notation "Old(" m ")" => facetVertexQuotientChart A (m).vertex (m).isVertex (m).dual
local notation "B(" m ")" => facetVertexRadialBase A (m).vertex (m).isVertex (m).dual
local notation "T(" m "," n ")" =>
  facetVertexQuotientTransition A (m).vertex (n).vertex (m).isVertex (n).isVertex (m).dual (n).dual

/-- The exact previously checked chart, postcomposed only with a continuous
linear reindexing to a common complex-coordinate real manifold model. -/
def facetQuotientFixedComplexChart (m : Mark) : OpenPartialHomeomorph Q M₀ :=
  (Old(m)).transHomeomorph (L m).toHomeomorph

local notation "Chart" => facetQuotientFixedComplexChart A

theorem facetQuotientFixedComplexChart_source (m : Mark) :
    (Chart m).source = facetVertexQuotientWindow A m.vertex := rfl

theorem facetQuotientFixedComplexChart_target (m : Mark) :
    (Chart m).target = (L m).symm ⁻¹' B(m) := rfl

theorem facetQuotientFixedComplexChart_apply (m : Mark) (x : Q) :
    Chart m x = L m (Old(m) x) := rfl

theorem facetQuotientFixedComplexChart_symm_apply (m : Mark) (u : M₀) :
    (Chart m).symm u = (Old(m)).symm ((L m).symm u) := rfl

theorem facetQuotientFixedComplexChart_project (m : Mark) (z : facetVertexLevelWindow A m.vertex) :
    Chart m (facetActualOrbitProject A z.val) =
      L m (facetVertexWindowCut A m.vertex m.isVertex m.dual z).val := by
  rw [facetQuotientFixedComplexChart_apply,facetVertexQuotientChart_on_projection]

theorem facetQuotientFixedComplexChart_positive (m : Mark) {u : M₀} (hu : u ∈ (Chart m).target) :
    (Chart m).symm u =
      facetActualOrbitProject A (facetVertexPositiveSection A m.vertex m.isVertex m.dual
        ⟨(L m).symm u,hu⟩).val :=
  facetVertexQuotientChart_symm_apply A m.vertex m.isVertex m.dual hu

def facetQuotientFixedComplexChange (m n : Mark) : OpenPartialHomeomorph M₀ M₀ :=
  (Chart m).symm.trans (Chart n)

local notation "Change" => facetQuotientFixedComplexChange A

theorem facetQuotientFixedComplexChange_source (m n : Mark) :
    (Change m n).source = (L m).symm ⁻¹' (T(m,n)).source := rfl

theorem facetQuotientFixedComplexChange_coe (m n : Mark) :
    (Change m n : M₀ → M₀) = L n ∘ T(m,n) ∘ (L m).symm := rfl

theorem facetQuotientFixedComplexChange_contDiffOn (m n : Mark) :
    ContDiffOn ℝ ∞ (Change m n : M₀ → M₀) (Change m n).source := by
  rw [facetQuotientFixedComplexChange_coe,facetQuotientFixedComplexChange_source]
  exact (L n).contDiff.comp_contDiffOn
    ((facetVertexQuotientTransition_contDiffOn A m.vertex n.vertex m.isVertex n.isVertex m.dual
      n.dual).comp (L m).symm.contDiff.contDiffOn (fun _ h ↦ h))

#print axioms facetQuotientActiveIndexEquiv
#print axioms facetQuotientComplexCoordinates_apply
#print axioms facetQuotientFixedComplexChart_source
#print axioms facetQuotientFixedComplexChart_target
#print axioms facetQuotientFixedComplexChart_project
#print axioms facetQuotientFixedComplexChart_positive
#print axioms facetQuotientFixedComplexChange_source
#print axioms facetQuotientFixedComplexChange_coe
#print axioms facetQuotientFixedComplexChange_contDiffOn
end CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
