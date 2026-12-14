import CannasHarness.Chapter29ActualFacetZeroModelDimension

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff
namespace CannasHarness.Chapter29ActualFacetZeroFixedModelCharts
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetAllZeroRegularCharts
open CannasHarness.Chapter29ActualFacetZeroSliceChart
open CannasHarness.Chapter29ActualFacetZeroSliceTransition
open CannasHarness.Chapter29ActualFacetAllZeroSliceCharts
open CannasHarness.Chapter29ActualFacetZeroModelDimension

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (hP : IsCompact P) (hV : FacetVertexActiveIndependent A)

local notation "SChart" => facetAllZeroSliceChart A hP hV
local notation "RChart" => facetAllNativeZeroRegularChart A hP hV
local notation "Lin" => facetZeroModelEquiv A hP hV
local notation "Trans(" x "," y ")" => facetZeroSliceTransition A (RChart x) (RChart y)

/-- The actual inherited zero slice postcomposed with the derived
continuous linear equivalence to one fixed real model. -/
def facetZeroFixedModelChart (x : facetLevel A) :
    OpenPartialHomeomorph (facetLevel A) (facetZeroModel A) :=
  (SChart x).transHomeomorph (Lin x).toHomeomorph

local notation "Chart" => facetZeroFixedModelChart A hP hV

theorem facetZeroFixedModelChart_source (x : facetLevel A) :
    (Chart x).source = (SChart x).source := rfl

theorem facetZeroFixedModelChart_target (x : facetLevel A) :
    (Chart x).target = (Lin x).symm ⁻¹' (SChart x).target := rfl

theorem facetZeroFixedModelChart_apply (x p : facetLevel A) :
    Chart x p = Lin x (SChart x p) := rfl

theorem facetZeroFixedModelChart_symm_apply (x : facetLevel A) (u : facetZeroModel A) :
    (Chart x).symm u = (SChart x).symm ((Lin x).symm u) := rfl

theorem facetZeroFixedModelChart_center (x : facetLevel A) :
    x ∈ (Chart x).source ∧ Chart x x = 0 := by
  have h := facetAllZeroSliceChart_center A hP hV x
  refine ⟨h.1,?_⟩
  rw [facetZeroFixedModelChart_apply,h.2,map_zero]

theorem facetZeroFixedModelChart_ambientInv_smooth (x : facetLevel A) :
    ContDiffOn ℝ ∞ (fun u ↦ ((Chart x).symm u).val) (Chart x).target := by
  exact (facetZeroSliceChart_inv_val_contDiffOn A (RChart x)).comp
    (Lin x).symm.contDiff.contDiffOn (fun _ h ↦ h)

def facetZeroFixedModelChange (x y : facetLevel A) :
    OpenPartialHomeomorph (facetZeroModel A) (facetZeroModel A) :=
  (Chart x).symm.trans (Chart y)

local notation "Change" => facetZeroFixedModelChange A hP hV

theorem facetZeroFixedModelChange_source (x y : facetLevel A) :
    (Change x y).source = (Lin x).symm ⁻¹' (Trans(x,y)).source := rfl

theorem facetZeroFixedModelChange_target (x y : facetLevel A) :
    (Change x y).target = (Lin y).symm ⁻¹' (Trans(x,y)).target := rfl

theorem facetZeroFixedModelChange_coe (x y : facetLevel A) :
    (Change x y : facetZeroModel A → facetZeroModel A) =
      (Lin y) ∘ (Trans(x,y)) ∘ (Lin x).symm := rfl

/-- The true fixed-model change is the verified slice overlap,
conjugated by the two derived linear coordinate maps. -/
theorem facetZeroFixedModelChange_smooth (x y : facetLevel A) :
    ContDiffOn ℝ ∞ (Change x y) (Change x y).source := by
  rw [facetZeroFixedModelChange_coe,facetZeroFixedModelChange_source]
  exact (Lin y).contDiff.comp_contDiffOn
    ((facetZeroSliceTransition_contDiffOn A (RChart x) (RChart y)).comp
      (Lin x).symm.contDiff.contDiffOn (fun _ h ↦ h))

theorem facetZeroFixedModelChange_symm (x y : facetLevel A) :
    (Change x y).symm = Change y x := by
  unfold facetZeroFixedModelChange
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.symm_symm]

theorem facetZeroFixedModelChange_symm_smooth (x y : facetLevel A) :
    ContDiffOn ℝ ∞ (Change x y).symm (Change x y).target := by
  change ContDiffOn ℝ ∞ (Change x y).symm (Change x y).symm.source
  rw [facetZeroFixedModelChange_symm]
  exact facetZeroFixedModelChange_smooth A hP hV y x

#print axioms facetZeroFixedModelChart_center
#print axioms facetZeroFixedModelChart_ambientInv_smooth
#print axioms facetZeroFixedModelChange_source
#print axioms facetZeroFixedModelChange_target
#print axioms facetZeroFixedModelChange_coe
#print axioms facetZeroFixedModelChange_smooth
#print axioms facetZeroFixedModelChange_symm_smooth
end CannasHarness.Chapter29ActualFacetZeroFixedModelCharts
