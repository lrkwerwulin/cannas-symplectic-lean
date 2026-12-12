import CannasHarness.Chapter29ActualResidualIntrinsicStabilizer
import CannasHarness.Chapter29ActiveNormalsPolytopeIntrinsic
import CannasHarness.Chapter29BookFixedStockAction
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29FixedStockIntrinsicStabilizer
open CannasHarness.Smooth
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter29OriginalResidualTorusAction
open CannasHarness.Chapter29OriginalResidualActiveStabilizer
open CannasHarness.Chapter29ActiveRealNormalKernel
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29BookUnitPeriod
open CannasHarness.Chapter29BoundaryPivotActiveNormalSpan
open CannasHarness.Chapter29ActualResidualIntrinsicStabilizer
open CannasHarness.Chapter29ActiveNormalsPolytopeIntrinsic
open CannasHarness.Chapter29IntegralBasisCircleMarking
open CannasHarness.Chapter29BookFixedStockAction
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma P p))
local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "CSQ" => actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "TS" => Fin m→Circle
local notation "BZ" => (actualOriginalNormalPivotData Gamma normal bounds P S hCompact q hq hPrim hCharts).basis
local notation "RR" => actualResidualRealBasis Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "rho" => integralBasisCircleMap Gamma Z0 BZ
local notation "resAct" => actualResidualTorusAction Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
local notation "psiS" => actualBookFixedStockAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "muQ" => actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "expS" => fixedBookStockExp R0
local notation "spanA" => actualActiveOriginalNormalSpan Gamma normal bounds P S

/-- Exact full stabilizer in the FIXED stock marked product of Circles,
not an abstract stabilizer dimension or an unstated identification
of two angular frames. -/
theorem actualBookFixedStockFix_iff_active_normal_exp (b : Q0) (g : TS) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    letI := standardCircleProductChartedSpace (Fin m)
    (psiS).action g b=b↔∃v∈spanA (muQ b),expS v 1=g := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  letI := standardCircleProductChartedSpace (Fin m)
  change resAct (rho g) b=b↔_
  rw [←actualOriginalResidualStabilizer_mem Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts,
    actualOriginalResidualStabilizer_mem_iff_active_normal_exp Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts]
  have hR (k : Fin n) : RR k=((BZ) k).val := actualPeriodBasisRealExtension_value Gamma Z0 R0 h0 BZ k
  let E0 := integralBasisCircleEquiv Gamma Z0 BZ R0 RR (fun i↦(h0 i).symm) hR
  constructor
  · rintro ⟨v,hv,h⟩
    refine ⟨v,hv,(E0).injective ?_⟩
    exact (fixedBookStockExp_calibration Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v 1).trans h
  · rintro ⟨v,hv,h⟩
    exact ⟨v,hv,(fixedBookStockExp_calibration Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v 1).symm.trans
      (congrArg rho h)⟩

/-- The same actual fixed-stock stabilizer can be read from ANY valid
finite halfspace presentation of the same moment carrier. It is
determined by that carrier's true local two-sided directions, after
the stock marking and standard period have actually been fixed. -/
theorem actualBookFixedStockStabilizer_other_presentation {I' : Type*}
    (Gamma' : AddSubgroup D) (normal' : I'→Gamma') (bounds' : I'→ℝ)
    (S' : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma' normal') bounds' P)
    (b : Q0) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    letI := standardCircleProductChartedSpace (Fin m)
    {g : TS | (psiS).action g b=b}=
      (fun v : D↦expS v 1) '' (actualActiveOriginalNormalSpan Gamma' normal' bounds' P S' (muQ b) : Set D) := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  letI := standardCircleProductChartedSpace (Fin m)
  have hb : muQ b∈P :=
    (congrArg (fun U : Set (D→L[ℝ]ℝ)↦muQ b∈U)
      (actualOriginalResidualMoment_image Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts)).mp ⟨b,rfl⟩
  rw [←actualActiveOriginalNormalSpan_presentation_independent Gamma normal bounds P S Gamma' normal' bounds' S' (muQ b) hb]
  ext g
  exact actualBookFixedStockFix_iff_active_normal_exp Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts b g
end CannasHarness.Chapter29FixedStockIntrinsicStabilizer
