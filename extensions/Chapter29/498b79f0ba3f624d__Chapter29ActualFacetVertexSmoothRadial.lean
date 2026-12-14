import CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
import CannasHarness.Chapter29ActualFacetZeroSmoothCorestriction
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter29ActualFacetVertexSmoothRadial
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetAllZeroRegularCharts
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroSmoothCorestriction
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29ActualFacetVertexAffineRadialReadout
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (v : (K → ℝ) →L[ℝ] ℝ) (hv : v ∈ P.extremePoints ℝ) (D : FacetVertexIntegralDual A v)

local notation "V" => (facetPhysicalActive A v → ℂ)
local notation "Vstar" => ((K → ℝ) →L[ℝ] ℝ)
local notation "U" => (↥A.indices → ℂ)
local notation "J" => facetPhysicalActive A v
local notation "J₀" => facetPhysicalInactive A v
local notation "IV" => 𝓘(ℝ,V)
local notation "IU" => 𝓘(ℝ,U)
local notation "W" => facetVertexRadialBase A v hv D
local notation "q" => facetVertexAffineCovector A v hv D

/-- The affine physical covector is smooth across collapsed active
coordinates: it depends polynomially on their squared complex norms. -/
theorem facetVertexAffineCovector_contDiff : ContDiff ℝ ∞ q := by
  classical
  unfold facetVertexAffineCovector
  have h (i : J) : ContDiff ℝ ∞
      (fun u : V ↦ (A.bounds i.val.val - Complex.normSq (u i) / 2) •
        ((facetVertexOriginalRealBasis A v hv D).coord i).toContinuousLinearMap) := by
    have hsq : ContDiff ℝ ∞ (fun u : V ↦ Complex.normSq (u i)) := by
      simpa only [Complex.normSq_eq_norm_sq] using (contDiff_apply ℝ ℂ i :
        ContDiff ℝ ∞ (fun u : V ↦ u i)).norm_sq ℝ
    exact (contDiff_const.sub (hsq.div_const 2)).smul contDiff_const
  generalize (Finset.univ : Finset J) = s
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (contDiff_const : ContDiff ℝ ∞ (fun _ : V ↦ (0 : Vstar)))
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i).add ih

/-- Smoothness of the prescribed positive inactive radii uses the exact
strict slack of the original chart; no assertion at an inactive zero. -/
theorem facetVertexInactiveRadius_contDiffOn (j : J₀) :
    ContDiffOn ℝ ∞ (fun u : V ↦ facetVertexInactiveRadius A v hv D u j) W := by
  have he : ContDiff ℝ ∞ (fun u : V ↦ q u (realRow (A.rows j.val.val))) :=
    ((ContinuousLinearMap.apply ℝ ℝ (realRow (A.rows j.val.val))).contDiff.comp
      (facetVertexAffineCovector_contDiff A v hv D))
  have hs : ContDiff ℝ ∞ (fun u : V ↦ 2 * (A.bounds j.val.val - q u (realRow (A.rows j.val.val)))) :=
    contDiff_const.mul (contDiff_const.sub he)
  intro u hu
  exact (hs.contDiffAt.sqrt
    (mul_ne_zero (by norm_num) (sub_pos.mpr (hu j)).ne')).contDiffWithinAt

theorem facetVertexRadialTuple_contDiffOn :
    ContDiffOn ℝ ∞ (facetVertexRadialTuple A v hv D) W := by
  apply contDiffOn_pi.mpr
  intro i
  by_cases hi : v (realRow (A.rows i.val)) = A.bounds i.val
  · let j : J := ⟨i,hi⟩
    exact ((contDiff_apply ℝ ℂ j : ContDiff ℝ ∞ (fun u : V ↦ u j)).contDiffOn).congr
      (fun u _ ↦ facetVertexRadialTuple_active A v hv D u j)
  · let j : J₀ := ⟨i,hi⟩
    exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn
      (facetVertexInactiveRadius_contDiffOn A v hv D j))).congr
      (fun u _ ↦ facetVertexRadialTuple_inactive A v hv D u j)

def facetVertexRadialOpens : Opens V := ⟨W,facetVertexRadialBase_isOpen A v hv D⟩

local notation "WO" => facetVertexRadialOpens A v hv D

theorem facetVertexRadialTuple_contMDiff :
    ContMDiff IV IU ∞ (fun u : WO ↦ facetVertexRadialTuple A v hv D u.val) := by
  intro u
  apply contMDiffAt_subtype_iff.mpr
  exact contMDiffAt_iff_contDiffAt.mpr ((facetVertexRadialTuple_contDiffOn A v hv D).contDiffAt
    ((facetVertexRadialBase_isOpen A v hv D).mem_nhds u.property))

/-- The same literal radial representative is smooth into the already
constructed native zero atlas. It is not a section into a surrogate level. -/
theorem facetVertexPositiveSection_contMDiff_level (hP : IsCompact P)
    (hV : FacetVertexActiveIndependent A) :
    letI := facetZeroNativeChartedSpace A hP hV
    ContMDiff IV 𝓘(ℝ,facetZeroModel A) ∞ (fun u : WO ↦ (facetVertexPositiveSection A v hv D u).val) := by
  letI := facetZeroNativeChartedSpace A hP hV
  exact (facetZero_contMDiff_iff_ambient A hP hV IV
    (fun u : WO ↦ (facetVertexPositiveSection A v hv D u).val)).mpr
    (facetVertexRadialTuple_contMDiff A v hv D)

#print axioms facetVertexAffineCovector_contDiff
#print axioms facetVertexInactiveRadius_contDiffOn
#print axioms facetVertexRadialTuple_contDiffOn
#print axioms facetVertexRadialTuple_contMDiff
#print axioms facetVertexPositiveSection_contMDiff_level
end CannasHarness.Chapter29ActualFacetVertexSmoothRadial
