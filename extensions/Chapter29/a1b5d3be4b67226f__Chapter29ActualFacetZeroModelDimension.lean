import CannasHarness.Chapter29ActualFacetAllZeroSliceCharts
import CannasHarness.Chapter29ActualFacetRegularFiniteSplit

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Module
namespace CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetNativeZeroJet
open CannasHarness.Chapter29ActualFacetRegularFiniteSplit
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetAllZeroRegularCharts

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)

local instance facetModelTargetNorm (D : ActualPrimitiveFacetPresentation K I P) :
    NormedAddCommGroup (facetRestrictedMomentTarget D) := inferInstance
local instance facetModelTargetSpace (D : ActualPrimitiveFacetPresentation K I P) :
    NormedSpace ℝ (facetRestrictedMomentTarget D) := inferInstance
local instance facetModelTargetFiniteDim (D : ActualPrimitiveFacetPresentation K I P) :
    FiniteDimensional ℝ (facetRestrictedMomentTarget D) :=
  facetRestrictedMomentTarget_finiteDimensional D

/-- The common real dimension depends on the one ambient facet
presentation and its actual restricted-moment target, not on a point. -/
def facetZeroModelDimension : ℕ :=
  finrank ℝ (↥A.indices → ℂ) - finrank ℝ (facetRestrictedMomentTarget A)

abbrev facetZeroModel := Fin (facetZeroModelDimension A) → ℝ

theorem facetZeroModelDimension_eq :
    facetZeroModelDimension A =
      2 * Fintype.card ↥A.indices - finrank ℝ (facetRestrictedMomentTarget A) := by
  rw [facetZeroModelDimension,Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex,Nat.mul_comm]

variable (hP : IsCompact P) (hV : FacetVertexActiveIndependent A) (x : facetLevel A)

/-- Rank-nullity for the literal derivative of the native restricted
moment. The full target rank follows from the derived onto theorem. -/
theorem facetZeroNativeJet_rank_balance (hP : IsCompact P) (hV : FacetVertexActiveIndependent A) (x : facetLevel A) :
    finrank ℝ (facetRestrictedMomentTarget A) + finrank ℝ (facetLevelTangentKernel A x.val) =
      finrank ℝ (↥A.indices → ℂ) := by
  let L := (facetRestrictedMomentJet A x.val).toLinearMap
  have htop : L.range = ⊤ := LinearMap.range_eq_top.mpr (facetAllNativeZeroJet_onto A hP hV x)
  have h := L.finrank_range_add_finrank_ker
  rw [htop,finrank_top] at h
  exact h

theorem facetZeroNativeJet_kernel_finrank (hP : IsCompact P) (hV : FacetVertexActiveIndependent A) (x : facetLevel A) :
    finrank ℝ (facetLevelTangentKernel A x.val) = facetZeroModelDimension A := by
  have h := facetZeroNativeJet_rank_balance A hP hV x
  unfold facetZeroModelDimension
  omega

/-- Construct the continuous linear change of model; no equivalence
for the individual zero point is part of the input. -/
def facetZeroModelEquiv : facetLevelTangentKernel A x.val ≃L[ℝ] facetZeroModel A :=
  ContinuousLinearEquiv.ofFinrankEq <| by
    rw [Module.finrank_fin_fun]
    exact facetZeroNativeJet_kernel_finrank A hP hV x

#print axioms facetZeroModelDimension_eq
#print axioms facetZeroNativeJet_rank_balance
#print axioms facetZeroNativeJet_kernel_finrank
#print axioms facetZeroModelEquiv
end CannasHarness.Chapter29ActualFacetZeroModelDimension
