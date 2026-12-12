import CannasHarness.Chapter29ActualCanonicalMixedPivotWindows
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxRecDepth 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology TopologicalSpace
open scoped Manifold ContDiff
namespace RawActualCanonicalBookMixedChart
open CannasHarness.Chapter29ActualCanonicalMixedPivotWindows
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalZeroNativeTangents
open CannasHarness.Chapter29OriginalZeroNativeSubmersion
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualBoundaryPivotData
open CannasHarness.Chapter29ActualBoundaryPivotOpenSlice
open CannasHarness.Chapter29ActualBoundaryPivotGauge
open CannasHarness.Chapter29ActualBoundaryPivotGaugeInverse
open CannasHarness.Chapter29ActualBoundaryPivotQuotientChart
open CannasHarness.Chapter29ActualBoundaryPivotSmoothSection
open CannasHarness.Chapter29ActualBoundarySmoothGaugeRead
open CannasHarness.Chapter29ActualBoundaryPivotDiffeomorph
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter28ActualNativePatchWindow
open CannasHarness.Chapter28ActualCoordinateReindexWindows
open CannasHarness.Chapter28ActualNativeMixedPatchFromComplex
open CannasHarness.Chapter28ActualBookFiniteMixedPolar
open CannasHarness.Chapter28ActualStockBookScalarPolarDiffeomorph
open CannasHarness.Chapter28ActualUniformMixedOrbitWindow
open CannasHarness.Chapter28ActualMixedSeamPhaseCoefficients
open CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates
variable {D I : Type 0} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma P p))
  (xi : D→L[ℝ]ℝ) (hxi : xi∈P)

local notation "Q₀" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "mu₀" => actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

/-- Expose the raw original construction: B, the compatible pivot set
at the actual original covector xi, is constructed from the existing
irredundant facet and vertex data, never a mixed-chart assumption. -/
theorem raw_actual_canonical_whole_fiber_window (hxi : xi∈P) :
    ∃ B : ActualBoundaryPivotData (n:=n) Gamma normal bounds P S xi,
      ∀z : Q₀,mu₀ z=xi → z∈actualCanonicalMixedQuotientOpen
        Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B := by
  obtain ⟨B⟩ := exists_actual_boundary_pivots Gamma normal bounds P S hCompact hPrim hCharts xi hxi
  exact ⟨B,actualCanonicalMixedQuotientOpen_contains_fiber Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts B hxi⟩

end RawActualCanonicalBookMixedChart

#print axioms CannasHarness.Chapter29ActualCanonicalMixedPivotWindows.actualCanonicalActivePivotIndices
#print axioms CannasHarness.Chapter29ActualCanonicalMixedPivotWindows.actualCanonicalPivotSplit
#print axioms CannasHarness.Chapter29ActualCanonicalMixedPivotWindows.actualCanonicalMixedFreeBounds
#print axioms CannasHarness.Chapter29ActualCanonicalMixedPivotWindows.actualCanonicalMixedFreeCenter
#print axioms CannasHarness.Chapter29ActualCanonicalMixedPivotWindows.actualCanonicalReindexedPivotDiffeomorph
#print axioms CannasHarness.Chapter29ActualCanonicalMixedPivotWindows.actualCanonicalMixedQuotientOpen
#print axioms CannasHarness.Chapter29ActualCanonicalMixedPivotWindows.actualCanonicalMixedModelOpen
#print axioms CannasHarness.Chapter29ActualCanonicalMixedPivotWindows.actualCanonicalMixedChart
#print axioms CannasHarness.Chapter29ActualCanonicalMixedPivotWindows.actualCanonicalMixedChart_pivot_readout
#print axioms CannasHarness.Chapter29ActualCanonicalMixedPivotWindows.actualCanonicalMixedQuotientOpen_contains_fiber
#print axioms CannasHarness.Chapter29ActualCanonicalMixedPivotWindows.actualCanonicalMixedFreeCenter_lt
#print axioms CannasHarness.Chapter29ActualCanonicalMixedPivotWindows.actualCanonicalMixedModelOpen_contains_full_center
#print axioms CannasHarness.Chapter29ActualCanonicalMixedPivotWindows.actualCanonicalMixedChart_has_uniform_window
#print axioms CannasHarness.Chapter29ActualCanonicalMixedPivotWindows.actualCanonicalMixedChart_free_moment
#print axioms CannasHarness.Chapter29ActualCanonicalMixedPivotWindows.actualCanonicalMixedChart_active_moment
#print axioms RawActualCanonicalBookMixedChart.raw_actual_canonical_whole_fiber_window
