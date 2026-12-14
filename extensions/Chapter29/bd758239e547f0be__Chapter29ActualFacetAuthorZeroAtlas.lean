import CannasHarness.Chapter29ActualFacetAuthorLevelDilation
import CannasHarness.Chapter29ActualFacetZeroNativeAtlas
import CannasHarness.Chapter29NativeHomeomorphicAtlas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetAuthorZeroAtlas
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetAuthorLinearDilation
open CannasHarness.Chapter29ActualFacetAuthorLevelDilation
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroFixedModelCharts
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29NativeHomeomorphicAtlas

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hV : FacetVertexActiveIndependent A)
local notation "EA" => (↥A.indices → ℂ)
local notation "EM" => facetZeroModel A
local notation "IM" => 𝓘(ℝ,EM)
local notation "D" => facetAuthorDilation A
local notation "W" => facetAuthorLevel A
local notation "Z" => facetLevel A
local notation "L" => facetAuthorLevelHomeomorph A
local notation "ZA" => facetZeroNativeChartedSpace A hP hV
local notation "ZC" => facetZeroFixedModelChart A hP hV

/-- Pull the true fixed-model regular zero chart back by the exact
restricted linear dilation, retaining the original inherited topology. -/
def facetAuthorZeroFixedChart (w : W) : OpenPartialHomeomorph W EM :=
  (L).toOpenPartialHomeomorph.trans (ZC (L w))

local notation "WC" => facetAuthorZeroFixedChart A hP hV

theorem facetAuthorZeroFixedChart_source (w : W) :
    (WC w).source = L ⁻¹' (ZC (L w)).source := by
  rw [facetAuthorZeroFixedChart,OpenPartialHomeomorph.trans_source]
  simp

theorem facetAuthorZeroFixedChart_target (w : W) :
    (WC w).target = (ZC (L w)).target := by
  rw [facetAuthorZeroFixedChart,OpenPartialHomeomorph.trans_target]
  simp

theorem facetAuthorZeroFixedChart_apply (w x : W) :
    WC w x = ZC (L w) (L x) := rfl

theorem facetAuthorZeroFixedChart_symm_apply (w : W) (u : EM) :
    (WC w).symm u = (L).symm ((ZC (L w)).symm u) := rfl

/-- Literal inverse formula in every author coordinate: divide the
actual ambient inverse graph by √(2π). It is not an abstract atlas. -/
theorem facetAuthorZeroFixedChart_symm_eval (w : W) (u : EM) (i : ↥A.indices) :
    ((WC w).symm u).val i =
      facetAuthorDilationScale⁻¹ • ((ZC (L w)).symm u).val i :=
  facetAuthorDilation_inv_apply A ((ZC (L w)).symm u).val i

theorem facetAuthorZeroFixedChart_transition (w x : W) :
    (WC w).symm.trans (WC x) = (ZC (L w)).symm.trans (ZC (L x)) :=
  nativeHomeomorphic_transition (L) _ _

theorem facetAuthorZeroFixedChart_center (w : W) :
    w ∈ (WC w).source ∧ WC w w = 0 := by
  have h := facetZeroFixedModelChart_center A hP hV (L w)
  exact ⟨by rw [facetAuthorZeroFixedChart_source]; exact h.1,h.2⟩

@[implicit_reducible]
def facetAuthorZeroChartedSpace : ChartedSpace EM W :=
  letI := ZA
  nativeHomeomorphicChartedSpace (H := EM) (L)

local notation "WA" => facetAuthorZeroChartedSpace A hP hV

theorem facetAuthorZero_chartAt (w : W) :
    letI := WA
    chartAt EM w = WC w := rfl

theorem facetAuthorZero_isManifold :
    letI := WA
    IsManifold IM ∞ W := by
  letI := ZA
  letI := facetZeroNative_isManifold A hP hV
  exact nativeHomeomorphicIsManifold (H := EM) (L)

def facetAuthorZeroDiffeomorph :
    letI := ZA
    letI := WA
    W ≃ₘ⟮IM, IM⟯ Z := by
  letI := ZA
  exact nativeHomeomorphicDiffeomorph (H := EM) (L)

theorem facetAuthorZeroDiffeomorph_apply (w : W) :
    letI := ZA
    letI := WA
    facetAuthorZeroDiffeomorph A hP hV w = L w := rfl

theorem facetAuthorZeroDiffeomorph_symm_apply (z : Z) :
    letI := ZA
    letI := WA
    (facetAuthorZeroDiffeomorph A hP hV).symm z = (L).symm z := rfl

#print axioms facetAuthorZeroFixedChart_source
#print axioms facetAuthorZeroFixedChart_target
#print axioms facetAuthorZeroFixedChart_apply
#print axioms facetAuthorZeroFixedChart_symm_apply
#print axioms facetAuthorZeroFixedChart_symm_eval
#print axioms facetAuthorZeroFixedChart_transition
#print axioms facetAuthorZeroFixedChart_center
#print axioms facetAuthorZeroChartedSpace
#print axioms facetAuthorZero_chartAt
#print axioms facetAuthorZero_isManifold
#print axioms facetAuthorZeroDiffeomorph
#print axioms facetAuthorZeroDiffeomorph_apply
#print axioms facetAuthorZeroDiffeomorph_symm_apply
end CannasHarness.Chapter29ActualFacetAuthorZeroAtlas
