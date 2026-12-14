import CannasHarness.Chapter29ActualFacetRegularFiniteSplit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Filter Topology
open scoped ContDiff
namespace CannasHarness.Chapter29ActualFacetConstructedRegularChart
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetNativeZeroJet
open CannasHarness.Chapter29ActualFacetRegularChartTransport
open CannasHarness.Chapter29ActualFacetRegularFiniteSplit

variable {K I J : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)

local instance facetConstructTargetNorm (D : ActualPrimitiveFacetPresentation K I P) :
    NormedAddCommGroup (facetRestrictedMomentTarget D) := inferInstance
local instance facetConstructTargetSpace (D : ActualPrimitiveFacetPresentation K I P) :
    NormedSpace ℝ (facetRestrictedMomentTarget D) := inferInstance

variable (z : facetLevel A) (h : Surjective (facetRestrictedMomentJet A z.val))
local notation "V" => (↥A.indices → ℂ)
local notation "F" => facetRestrictedMomentTarget A
local notation "W" => facetLevelTangentKernel A z.val
local notation "aug" => facetRegularAugmentedCoordinate A h

theorem facetRegularAugmentedCoordinate_center :
    aug z.val = (0,0) := by
  change (facetRestrictedMoment A z.val,facetRegularKernelProjection A h (z.val-z.val)) = _
  rw [(facetRestrictedMoment_zero_iff A z.val).mpr z.property,sub_self,map_zero]

/-- Construct an honest regular normal chart on the same literal
zero space using only the actual onto native derivative and the
finite-dimensional splitting. The inverse is the stock inverse-function
construction, with a true open shrink so it is smooth on its full target. -/
def facetConstructedRegularChart : FacetRegularChart A z := by
  let f : V → F × W := aug
  let E := facetRegularSplitEquiv A h
  have hs : ContDiff ℝ ∞ f := facetRegularAugmentedCoordinate_contDiff A h
  have hj : HasFDerivAt f E.toContinuousLinearMap z.val :=
    facetRegularAugmentedCoordinate_hasFDerivAt A h
  let Hs := hs.contDiffAt.hasStrictFDerivAt' hj (by simp)
  let H₀ := Hs.toOpenPartialHomeomorph f
  let U := (fderiv ℝ f) ⁻¹' range (((↑) : (V ≃L[ℝ] (F × W)) → (V →L[ℝ] (F × W))))
  have hU : IsOpen U :=
    ContinuousLinearEquiv.isOpen.preimage (hs.continuous_fderiv (by simp))
  have hzU : z.val ∈ U := ⟨E,hj.fderiv.symm⟩
  let H := H₀.restrOpen U hU
  have hH : (H : V → F × W) = f := rfl
  have hC : f z.val = (0,0) := facetRegularAugmentedCoordinate_center A z h
  refine {
    coordinates := H
    regular := h
    center_mem := ⟨Hs.mem_toOpenPartialHomeomorph_source,hzU⟩
    center_value := hC
    moment_coordinate := fun _ ↦ rfl
    forward_smooth := hs
    inverse_smooth := ?_
    inverse_slice_jet := ?_ }
  · intro y hy
    obtain ⟨J,hJ⟩ := (H.map_target hy).2
    have hn : HasFDerivAt H J.toContinuousLinearMap (H.symm y) := by
      rw [hH,hJ]
      exact (hs.differentiable (by simp)).differentiableAt.hasFDerivAt
    exact (H.contDiffAt_symm hy hn (by rw [hH]; exact hs.contDiffAt)).contDiffWithinAt
  · have Hi : HasFDerivAt H.symm E.symm.toContinuousLinearMap (f z.val) :=
      Hs.to_localInverse.hasFDerivAt
    rw [hC] at Hi
    let j : W →L[ℝ] F × W := ContinuousLinearMap.inr ℝ F W
    have hin : HasFDerivAt (fun w : W ↦ H.symm (0,w))
        (E.symm.toContinuousLinearMap.comp j) (0 : W) :=
      Hi.comp (0 : W) j.hasFDerivAt
    have he : E.symm.toContinuousLinearMap.comp j = (W).subtypeL := by
      ext u i
      exact congrFun (facetRegularSplitEquiv_inverse_kernel A h u) i
    exact he ▸ hin

theorem facetConstructedRegularChart_exact_coordinates (x : V) :
    (facetConstructedRegularChart A z h).coordinates x =
      (facetRestrictedMoment A x,facetRegularKernelProjection A h (x-z.val)) := rfl

theorem facetConstructedRegularChart_exact_zero_slice (x : V) :
    facetAffineKernelLevel A x ↔
      ((facetConstructedRegularChart A z h).coordinates x).1 = 0 := by
  rw [facetConstructedRegularChart_exact_coordinates]
  exact (facetRestrictedMoment_zero_iff A x).symm

variable (B : ActualPrimitiveFacetPresentation K J P) (e : ↥A.indices ≃ ↥B.indices)
  (he : ∀ i, CannasHarness.Chapter29ActualPrimitiveFacetPresentation.actualPrimitiveFacetNormalBound A i =
    CannasHarness.Chapter29ActualPrimitiveFacetPresentation.actualPrimitiveFacetNormalBound B (e i))

/-- A normal chart and its exact relabeled normal chart both exist
from regularity on the one literal source level. No chart is supplied. -/
def facetConstructedRegularChart_pair :
    FacetRegularChart A z × FacetRegularChart B (facetLevelHomeomorph A B e he z) :=
  let C := facetConstructedRegularChart A z h
  ⟨C,facetRelabelRegularChart A B e he z C⟩

#print axioms facetConstructedRegularChart
#print axioms facetConstructedRegularChart_exact_coordinates
#print axioms facetConstructedRegularChart_exact_zero_slice
#print axioms facetConstructedRegularChart_pair
end CannasHarness.Chapter29ActualFacetConstructedRegularChart
