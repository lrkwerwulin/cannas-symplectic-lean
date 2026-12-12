import CannasHarness.Chapter29ActualCanonicalBookGlobalFromOrbitGerms
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology TopologicalSpace Function
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Chapter29ActualCanonicalFixedFiberOrbit
open CannasHarness.Smooth
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalZeroNativeSubmersion
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalResidualTorusAction
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter29OriginalResidualOrbitMoment
open CannasHarness.Chapter29ActualBookMarkedDualCoordinates
open CannasHarness.Chapter29BookFixedStockAction
open CannasHarness.Chapter29BookResidualNormalization
open CannasHarness.Chapter29IntegralBasisCircleMarking
open CannasHarness.Chapter29ActiveRealNormalKernel
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29ActualCanonicalBookGlueAction
open CannasHarness.Chapter29ActualBookMarkedInterior
open CannasHarness.Chapter29ActualCanonicalMixedFixedMarking
open CannasHarness.Chapter29ActualCanonicalBookGlobalFromLocal
open CannasHarness.Chapter29ActualBoundaryPivotMarking
open CannasHarness.Chapter29BookFixedStockAction
open CannasHarness.Chapter28NativeSaturatedMomentComparison
open CannasHarness.Chapter28ActualFiniteNativeMomentComparisonCover

variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma P p))
local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "HN" => CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts)
local notation "HZ" => ActualKernelLevelModel Gamma normal S.indices
local notation "HQ" => EuclideanSpace ℝ (Fin (Module.finrank ℝ HZ-Module.finrank ℝ HN))
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "CSQ" => actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "IMQ" => actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "muQ" => actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "muP" => actualOriginalResidualMomentToCarrier Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "phaseQ" => actualOriginalResidualPhaseMap Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
local notation "Tdual" => actualBookMarkedDualCoordinates R0
local notation "νBook" => ((Tdual : (D→L[ℝ]ℝ)→(Fin m→ℝ)) ∘ muQ)
local notation "Iᴺ" => 𝓘(ℝ,HQ)
local notation "Vₛ" => (Fin m→ℝ)
local notation "Tₛ" => (Fin m→Circle)
local notation "Poly" => ((Tdual) '' P)
local notation "actFixed" => actualBookCanonicalFixedMulAction Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts
local notation "OmegaBook" => actualBookReducedSymplecticForm Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts


local notation "RZ" => (actualOriginalNormalPivotData Gamma normal bounds P S hCompact q hq hPrim hCharts).basis
local notation "RR" => actualResidualRealBasis Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "rho" => integralBasisCircleMap Gamma Z0 RZ
local notation "resAct" => actualResidualTorusAction Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts

include R0 h0 in
/-- The same residual quotient is transitive on each moment fiber
under the FIXED original ambient torus, not only a local pivot
frame. The required surjectivity follows from the genuine
period-one exponential, even if the rank indexes differ syntactically. -/
theorem actualCanonicalBookFixedMarked_fiber_iff (y z : Q0) :
    letI := actFixed
    νBook y=νBook z↔∃ a : Tₛ,a•y=z := by
  letI := actFixed
  constructor
  · intro h
    have ht : muQ y=muQ z := (Tdual).injective h
    obtain ⟨t,htr⟩ := (actualOriginalResidualMoment_fiber_iff Gamma normal bounds Z0 R0 h0 P S
      hCompact q hq hPrim hCharts y z).mp ht
    have hR : ∀i,RR i=(RZ i).val :=
      actualPeriodBasisRealExtension_value Gamma Z0 R0 h0 RZ
    obtain ⟨v,hv⟩ := basedNativeCircleExp_surjective RR 1 one_ne_zero t
    refine ⟨basedNativeCircleExp R0 1 v,?_⟩
    change resAct (rho (basedNativeCircleExp R0 1 v)) y=z
    rw [integralBasisCircleMap_exp Gamma Z0 RZ R0 RR (fun i↦(h0 i).symm) hR,hv]
    exact htr
  · rintro ⟨g,rfl⟩
    exact (congrArg (Tdual) (actualBookCanonicalFixed_moment_invariant Gamma normal bounds Z0 R0 h0 P S
      hCompact q hq hPrim hCharts g y)).symm

end CannasHarness.Chapter29ActualCanonicalFixedFiberOrbit
