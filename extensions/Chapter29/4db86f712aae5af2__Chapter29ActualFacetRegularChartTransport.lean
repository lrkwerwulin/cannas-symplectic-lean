import CannasHarness.Chapter29ActualFacetNativeZeroJet
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped ContDiff
namespace CannasHarness.Chapter29ActualFacetRegularChartTransport
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetNativeZeroJet

variable {K I J : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (B : ActualPrimitiveFacetPresentation K J P)

local instance facetChartTargetNorm (D : ActualPrimitiveFacetPresentation K I P) :
    NormedAddCommGroup (facetRestrictedMomentTarget D) := inferInstance

local instance facetChartTargetSpace (D : ActualPrimitiveFacetPresentation K I P) :
    NormedSpace ℝ (facetRestrictedMomentTarget D) := inferInstance

/-- A genuine ambient regular normal chart of the actual zero level.
The same literal restricted moment is its first coordinate; its inverse
slice jet is the actual inclusion of the native derivative kernel. -/
structure FacetRegularChart (z : facetLevel A) where
  coordinates : OpenPartialHomeomorph (↥A.indices → ℂ)
    (facetRestrictedMomentTarget A × facetLevelTangentKernel A z.val)
  regular : Surjective (facetRestrictedMomentJet A z.val)
  center_mem : z.val ∈ coordinates.source
  center_value : coordinates z.val = (0,0)
  moment_coordinate : ∀ x, (coordinates x).1 = facetRestrictedMoment A x
  forward_smooth : ContDiff ℝ ∞ coordinates
  inverse_smooth : ContDiffOn ℝ ∞ coordinates.symm coordinates.target
  inverse_slice_jet : HasFDerivAt (fun u ↦ coordinates.symm (0,u))
    (facetLevelTangentKernel A z.val).subtypeL 0

variable (e : ↥A.indices ≃ ↥B.indices)
  (he : ∀ i, actualPrimitiveFacetNormalBound A i = actualPrimitiveFacetNormalBound B (e i))
  (z : facetLevel A) (C : FacetRegularChart A z)

local notation "L" => facetAmbientRelabel A B e
local notation "T" => facetLevelTangentRelabel A B e he z.val
local notation "U" => facetRestrictedMomentTargetRelabel A B e he
local notation "zB" => facetLevelHomeomorph A B e he z

def facetRegularTargetRelabel :
    (facetRestrictedMomentTarget A × facetLevelTangentKernel A z.val) ≃L[ℝ]
      (facetRestrictedMomentTarget B × facetLevelTangentKernel B (L z.val)) :=
  (U).prodCongr T

local notation "Jt" => facetRegularTargetRelabel A B e he z

def facetRelabelRegularCoordinates : OpenPartialHomeomorph (↥B.indices → ℂ)
    (facetRestrictedMomentTarget B × facetLevelTangentKernel B (L z.val)) :=
  ((L).symm.toHomeomorph.transOpenPartialHomeomorph C.coordinates).transHomeomorph (Jt).toHomeomorph

local notation "D" => facetRelabelRegularCoordinates A B e he z C

theorem facetRelabelRegularCoordinates_source :
    (D).source = (L).symm ⁻¹' C.coordinates.source := rfl

theorem facetRelabelRegularCoordinates_target :
    (D).target = (Jt).symm ⁻¹' C.coordinates.target := rfl

theorem facetRelabelRegularCoordinates_apply (x : ↥B.indices → ℂ) :
    D x = Jt (C.coordinates ((L).symm x)) := rfl

theorem facetRelabelRegularCoordinates_symm_apply
    (y : facetRestrictedMomentTarget B × facetLevelTangentKernel B (L z.val)) :
    (D).symm y = L (C.coordinates.symm ((Jt).symm y)) := rfl

theorem facetRelabelRegularCoordinates_level_window (x : ↥A.indices → ℂ) :
    L x ∈ (D).source ∧ facetAffineKernelLevel B (L x) ↔
      x ∈ C.coordinates.source ∧ facetAffineKernelLevel A x := by
  rw [facetRelabelRegularCoordinates_source,mem_preimage,(L).symm_apply_apply]
  exact and_congr_right fun _ ↦ (facetAffineKernelLevel_reindex A B e he x).symm

theorem facetRelabelRegularCoordinates_slice (u : facetLevelTangentKernel A z.val) :
    (D).symm (0,T u) = L (C.coordinates.symm (0,u)) := by
  rw [facetRelabelRegularCoordinates_symm_apply]
  have hj : Jt (0,u) = (0,T u) := by
    change (U 0,T u) = (0,T u)
    rw [map_zero]
  have hJ := (congrArg (Jt).symm hj.symm).trans ((Jt).symm_apply_apply (0,u))
  exact congrArg (fun v ↦ L (C.coordinates.symm v)) hJ

/-- Transport of an actual permitted regular chart. Both open-domain
maps and the inverse slice derivative are the same chart conjugated by
the checked ambient, target and tangent continuous linear equivalences. -/
def facetRelabelRegularChart : FacetRegularChart B zB where
  coordinates := D
  regular := by
    have h := (facetRestrictedMoment_onto_relabel_iff A B e he z.val).mp (by
      rw [facetRestrictedMoment_fderiv]
      exact C.regular)
    rwa [facetRestrictedMoment_fderiv] at h
  center_mem := by
    change (L).symm (L z.val) ∈ C.coordinates.source
    rw [(L).symm_apply_apply]
    exact C.center_mem
  center_value := by
    change Jt (C.coordinates ((L).symm (L z.val))) = (0,0)
    rw [(L).symm_apply_apply,C.center_value]
    exact (Jt).map_zero
  moment_coordinate x := by
    change U ((C.coordinates ((L).symm x)).1) = facetRestrictedMoment B x
    rw [C.moment_coordinate,← facetRestrictedMoment_relabel A B e he,(L).apply_symm_apply]
  forward_smooth := by
    change ContDiff ℝ ∞ (Jt ∘ C.coordinates ∘ (L).symm)
    exact (Jt).contDiff.comp (C.forward_smooth.comp (L).symm.contDiff)
  inverse_smooth := by
    change ContDiffOn ℝ ∞ (L ∘ C.coordinates.symm ∘ (Jt).symm) (D).target
    exact (L).contDiff.comp_contDiffOn
      (C.inverse_smooth.comp (Jt).symm.contDiff.contDiffOn (fun _ h ↦ h))
  inverse_slice_jet := by
    change HasFDerivAt (fun u : facetLevelTangentKernel B (L z.val) ↦ (D).symm (0,u))
      (facetLevelTangentKernel B (L z.val)).subtypeL 0
    have h0 : HasFDerivAt (fun u ↦ C.coordinates.symm (0,u))
        (facetLevelTangentKernel A z.val).subtypeL ((T).symm (0 : facetLevelTangentKernel B (L z.val))) := by
      rw [map_zero]
      exact C.inverse_slice_jet
    have h := h0.comp (0 : facetLevelTangentKernel B (L z.val))
      ((T).symm.toContinuousLinearMap.hasFDerivAt (x:=0))
    have hh := (L).toContinuousLinearMap.hasFDerivAt.comp (0 : facetLevelTangentKernel B (L z.val)) h
    have eqF : (fun u : facetLevelTangentKernel B (L z.val) ↦ (D).symm (0,u)) =
        L ∘ ((fun u ↦ C.coordinates.symm (0,u)) ∘ (T).symm) := by
      funext u
      simpa only [Function.comp_apply,(T).apply_symm_apply] using
        facetRelabelRegularCoordinates_slice A B e he z C ((T).symm u)
    have eqD : (L).toContinuousLinearMap.comp ((facetLevelTangentKernel A z.val).subtypeL.comp
        (T).symm.toContinuousLinearMap) = (facetLevelTangentKernel B (L z.val)).subtypeL := by
      ext u i
      have hu := congrArg Subtype.val ((T).apply_symm_apply u)
      exact congrFun hu i
    rw [eqF]
    exact eqD ▸ hh

#print axioms facetRelabelRegularCoordinates_level_window
#print axioms facetRelabelRegularCoordinates_slice
#print axioms facetRelabelRegularChart
end CannasHarness.Chapter29ActualFacetRegularChartTransport
