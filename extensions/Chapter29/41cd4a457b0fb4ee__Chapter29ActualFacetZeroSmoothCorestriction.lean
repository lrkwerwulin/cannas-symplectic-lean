import CannasHarness.Chapter29ActualFacetZeroSmoothInclusion
import Mathlib.Geometry.Manifold.ContMDiff.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetZeroSmoothCorestriction
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetRegularChartTransport
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetAllZeroRegularCharts
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroSmoothInclusion

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hV : FacetVertexActiveIndependent A)

local notation "Eamb" => (↥A.indices → ℂ)
local notation "H" => facetZeroModel A
local notation "Iz" => 𝓘(ℝ, H)
local notation "Ia" => 𝓘(ℝ, Eamb)
local notation "Atlas" => facetZeroNativeChartedSpace A hP hV
local notation "Incl" => facetZeroAmbientInclusion A
local notation "Normal" => facetAllNativeZeroRegularChart A hP hV
local notation "Lin" => facetZeroModelEquiv A hP hV

/-- Each exact preferred level chart's coordinate extractor has a
globally smooth ambient expression: the second original normal
coordinate followed by the derived model equivalence. -/
def facetZeroNativeAmbientChartReadout (x : facetLevel A) (u : Eamb) : H :=
  Lin x ((Normal x).coordinates u).2

theorem facetZeroNativeAmbientChartReadout_contDiff (x : facetLevel A) :
    ContDiff ℝ ∞ (facetZeroNativeAmbientChartReadout A hP hV x) :=
  (Lin x).contDiff.comp (Normal x).forward_smooth.snd

theorem facetZeroNative_extChartAt_ambientReadout (x p : facetLevel A) :
    letI := Atlas
    extChartAt Iz x p = facetZeroNativeAmbientChartReadout A hP hV x (Incl p) := by
  letI := Atlas
  rw [facetZeroNative_extChartAt A hP hV]
  rfl

section Source
variable {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  [TopologicalSpace N] [ChartedSpace G N] (J : ModelWithCorners ℝ F G)
  (f : N → facetLevel A)

/-- Smoothness into this literal zero level is precisely smoothness
after the actual ambient inclusion. The domain has any charted real
model; no group, submersion or quotient geometry is required. -/
theorem facetZero_contMDiffAt_iff_ambient (p : N) :
    letI := Atlas
    ContMDiffAt J Iz ∞ f p ↔ ContMDiffAt J Ia ∞ (Incl ∘ f) p := by
  letI := Atlas
  constructor
  · intro hf
    exact (facetZeroAmbientInclusion_contMDiff A hP hV (f p)).comp p hf
  · intro hf
    have hw := (contMDiffAt_iff.mp hf).2
    rw [extChartAt_model_space_eq_id] at hw
    change ContDiffWithinAt ℝ ∞ (fun u ↦ Incl (f ((extChartAt J p).symm u)))
      (range J) (extChartAt J p p) at hw
    apply contMDiffAt_iff.mpr
    refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (contMDiffAt_iff.mp hf).1,?_⟩
    have hEq : (extChartAt Iz (f p) : facetLevel A → H) ∘ f ∘ (extChartAt J p).symm =
        facetZeroNativeAmbientChartReadout A hP hV (f p) ∘ (fun u ↦ Incl (f ((extChartAt J p).symm u))) :=
      funext fun u ↦ facetZeroNative_extChartAt_ambientReadout A hP hV (f p) (f ((extChartAt J p).symm u))
    rw [hEq]
    exact (facetZeroNativeAmbientChartReadout_contDiff A hP hV (f p)).contDiffAt.comp_contDiffWithinAt _ hw

theorem facetZero_contMDiff_iff_ambient :
    letI := Atlas
    ContMDiff J Iz ∞ f ↔ ContMDiff J Ia ∞ (Incl ∘ f) := by
  letI := Atlas
  exact ⟨fun hf p ↦ (facetZero_contMDiffAt_iff_ambient A hP hV J f p).mp (hf p),
    fun hf p ↦ (facetZero_contMDiffAt_iff_ambient A hP hV J f p).mpr (hf p)⟩

end Source
#print axioms facetZeroNativeAmbientChartReadout_contDiff
#print axioms facetZeroNative_extChartAt_ambientReadout
#print axioms facetZero_contMDiffAt_iff_ambient
#print axioms facetZero_contMDiff_iff_ambient
end CannasHarness.Chapter29ActualFacetZeroSmoothCorestriction
