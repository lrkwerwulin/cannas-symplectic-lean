import CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSmooth
import CannasHarness.Chapter29ActualFacetZeroKernelPhaseDiffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetOriginalQuotientPointedSections
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroKernelPhaseDiffeomorph
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
open CannasHarness.Chapter29ActualFacetVertexWindowPhaseGauge
open CannasHarness.Chapter29ActualFacetVertexWindowOrbitProduct
open CannasHarness.Chapter29ActualFacetVertexSmoothRadial
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSmooth

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (m : FacetQuotientVertexMark A)

local notation "Z" => facetLevel A
local notation "G" => (facetPhaseNormal A).ker
local notation "π" => facetActualOrbitProject A
local notation "e" => facetQuotientFixedComplexChart A m
local notation "L" => facetQuotientComplexCoordinates A m
local notation "Ov" => facetQuotientChartOpens A m
local notation "Lv" => facetQuotientLevelOpens A m
local notation "Rv" => facetVertexRadialOpens A m.vertex m.isVertex m.dual
local notation "S" => facetVertexPositiveSection A m.vertex m.isVertex m.dual
local notation "Cut" => facetVertexWindowCut A m.vertex m.isVertex m.dual
local notation "Gauge" => facetVertexWindowGauge A m.vertex m.dual
local notation "Iz" => 𝓘(ℝ,facetZeroModel A)
local notation "Iq" => 𝓘(ℝ,K → ℂ)
local notation "Ir" => 𝓘(ℝ,facetPhysicalActive A m.vertex → ℂ)

/-- The actual original active coordinate recovered from the native quotient
chart in the fixed model; it remains in the same strict-slack radial domain. -/
def facetQuotientRadialCoordinate (x : Ov) : Rv :=
  ⟨(L).symm (e x.val),(e).map_source x.property⟩

local notation "Rad" => facetQuotientRadialCoordinate A m

def facetQuotientProjectedLevelWindowPoint (z : Lv) : Ov :=
  ⟨π z.val,(facetQuotientChartOpens_project_mem_iff A m z.val).mpr z.property⟩

local notation "Pr" => facetQuotientProjectedLevelWindowPoint A m

theorem facetQuotientRadialCoordinate_projected (z : Lv) : Rad (Pr z) = Cut z := by
  apply Subtype.ext
  change (L).symm (e (π z.val)) = (Cut z).val
  rw [facetQuotientFixedComplexChart_project A m z,ContinuousLinearEquiv.symm_apply_apply]

/-- A section on the actual projected vertex window: take the true positive
representative and rotate by the given element of the original kernel. -/
def facetQuotientRotatedSection (g : G) (x : Ov) : Z :=
  facetLevelRotation A g.val (S (Rad x)).val

local notation "Lift" => facetQuotientRotatedSection A m

theorem facetQuotientRotatedSection_project (g : G) (x : Ov) :
    π (Lift g x) = x.val := by
  let z := (S (Rad x)).val
  have h₁ : π (Lift g x) = π z :=
    (facetActualOrbitProject_fiber_iff A _ _).mpr
      ((facetOrbitRel_iff A (Lift g x) z).mpr ⟨g.val,g.property,rfl⟩)
  have h₂ : (e).symm (e x.val) = π z :=
    facetQuotientFixedComplexChart_positive A m ((e).map_source x.property)
  exact h₁.trans (h₂.symm.trans ((e).left_inv x.property))

/-- The phase is chosen from the actual given level point, so this genuine
local section passes through that point and not merely through its orbit. -/
def facetQuotientPointedSection (z : Lv) : Ov → Z := Lift (Gauge z)

local notation "Pointed" => facetQuotientPointedSection A m

theorem facetQuotientPointedSection_at_projected (z : Lv) : Pointed z (Pr z) = z.val := by
  unfold facetQuotientPointedSection facetQuotientRotatedSection
  rw [facetQuotientRadialCoordinate_projected A m z]
  exact congrArg Subtype.val (facetVertexWindow_reconstruct A m.vertex m.isVertex m.dual z)

theorem facetQuotientPointedSection_project (z : Lv) (x : Ov) :
    π (Pointed z x) = x.val := facetQuotientRotatedSection_project A m (Gauge z) x

variable (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)

local notation "hV" => facetVertex_realIndependent_of_integerReadouts A hInt
local notation "ZA" => facetZeroNativeChartedSpace A hP hV
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt

theorem facetQuotientRadialCoordinate_contMDiff :
    letI := QA
    ContMDiff Iq Ir ∞ Rad := by
  letI := QA
  apply (ContMDiff.subtypeVal_comp_iff Rv Rad).mp
  have he : ContMDiff Iq Iq ∞ (fun x : Ov ↦ e x.val) := by
    intro x
    apply (contMDiffAt_subtype_iff (U := Ov) (f := e)).mpr
    exact (facetQuotientFixedComplexChart_contMDiffOn A hP hInt m).contMDiffAt
      ((e).open_source.mem_nhds x.property)
  exact (L).symm.contDiff.contMDiff.comp he

theorem facetQuotientRotatedSection_contMDiff (g : G) :
    letI := ZA
    letI := QA
    ContMDiff Iq Iz ∞ (Lift g) := by
  letI := ZA
  letI := QA
  exact (facetKernelPhase_contMDiff A hP hV g).comp
    ((facetVertexPositiveSection_contMDiff_level A m.vertex m.isVertex m.dual hP hV).comp
      (facetQuotientRadialCoordinate_contMDiff A m hP hInt))

theorem facetQuotientPointedSection_contMDiff (z : Lv) :
    letI := ZA
    letI := QA
    ContMDiff Iq Iz ∞ (Pointed z) :=
  facetQuotientRotatedSection_contMDiff A m hP hInt (Gauge z)

#print axioms facetQuotientRadialCoordinate_projected
#print axioms facetQuotientRotatedSection_project
#print axioms facetQuotientPointedSection_at_projected
#print axioms facetQuotientPointedSection_project
#print axioms facetQuotientRadialCoordinate_contMDiff
#print axioms facetQuotientRotatedSection_contMDiff
#print axioms facetQuotientPointedSection_contMDiff
end CannasHarness.Chapter29ActualFacetOriginalQuotientPointedSections
