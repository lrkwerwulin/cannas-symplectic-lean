import CannasHarness.Chapter29ActualBoundaryPivotQuotientChart
import CannasHarness.Chapter29PredicateLevelNativeMaps
import Mathlib.Analysis.SpecialFunctions.Sqrt
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29ActualBoundaryPivotSmoothSection
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29ActualKernelMomentRegularValue
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29KernelZeroNativeTangentData
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29PredicateLevelNativeMaps
open CannasHarness.Chapter29ActualBoundaryPivotData
open CannasHarness.Chapter29ActualBoundaryPivotOpenSlice
open CannasHarness.Chapter29ActualBoundaryPivotQuotientChart
attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma P p))
  {xi : D→L[ℝ]ℝ} (B : ActualBoundaryPivotData (n:=n) Gamma normal bounds P S xi)
local notation "NN" => ActualBoundaryNonpivot Gamma normal bounds P S B
local notation "E" => actualPivotIndexEquiv B.pivot.index
local notation "X0" => Fin n→ℂ
local notation "A0" => S.indices→ℂ
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "pi0" => actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S
local notation "HN" => CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts)
local notation "HZ" => ActualKernelLevelModel Gamma normal S.indices
local notation "HQ" => EuclideanSpace ℝ (Fin (Module.finrank ℝ HZ-Module.finrank ℝ HN))
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "CSQ" => actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "W" => actualBoundaryPivotWindow Gamma normal bounds Z0 R0 h0 P S B
local notation "M" => actualBoundaryPivotMoment Gamma normal bounds Z0 R0 h0 P S B
local notation "fill" => actualBoundaryPivotFill Gamma normal bounds Z0 R0 h0 P S B
local notation "secZ" => actualBoundaryPivotZeroSection Gamma normal bounds Z0 R0 h0 P S B
local notation "V" => actualBoundaryQuotientWindow Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
local notation "secQ" => actualBoundaryQuotientSection Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B

/-- Actual complex-open chart source with its native open-subset atlas. -/
def actualBoundaryPivotComplexOpens : Opens X0 :=
  ⟨W,actualBoundaryPivotWindow_open Gamma normal bounds Z0 R0 h0 P S B⟩
local notation "WC" => actualBoundaryPivotComplexOpens Gamma normal bounds Z0 R0 h0 P S B

/-- Actual SAME quotient-open neighborhood with its inherited atlas. -/
def actualBoundaryPivotQuotientOpens : Opens Q0 :=
  ⟨V,actualBoundaryQuotientWindow_open Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B⟩
local notation "VQ" => actualBoundaryPivotQuotientOpens Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B

/-- Smoothness on the true nonpivot-positive window. No square root is
asserted smooth at a vanishing radicand; the pivot coordinates are
kept COMPLEX and may freely vanish. -/
theorem actualBoundaryPivotFill_contDiffOn : ContDiffOn ℝ ∞ fill W := by
  apply contDiffOn_pi.mpr
  intro j
  obtain ⟨k|i,rfl⟩ := (E).surjective j
  · refine (contDiff_apply ℝ ℂ k).contDiffOn.congr (fun w _↦?_ )
    rw [actualPivotIndexEquiv_pivot,actualBoundaryPivotFill_pivot]
  · let ev := ContinuousLinearMap.apply ℝ ℝ (normal i.val.val).val
    have hm : ContDiff ℝ ∞ (fun w : X0↦M w (normal i.val.val).val) :=
      ev.contDiff.comp (actualBoundaryPivotMoment_contDiff Gamma normal bounds Z0 R0 h0 P S B)
    have hr : ContDiff ℝ ∞ (fun w : X0↦2*(bounds i.val.val-M w (normal i.val.val).val)) :=
      contDiff_const.mul (contDiff_const.sub hm)
    have hs : ContDiffOn ℝ ∞ (fun w : X0↦Real.sqrt (2*(bounds i.val.val-M w (normal i.val.val).val))) W := by
      intro w hw
      exact (hr.contDiffAt.sqrt (ne_of_gt (by linarith [hw i]))).contDiffWithinAt
    refine (Complex.ofRealCLM.contDiff.comp_contDiffOn hs).congr (fun w _↦?_ )
    rw [actualPivotIndexEquiv_free,actualBoundaryPivotFill_nonpivot]
    rfl

theorem actualBoundaryPivotFill_contMDiff_open :
    ContMDiff 𝓘(ℝ,X0) 𝓘(ℝ,A0) ∞ (fun w : WC↦fill w.val) := by
  intro w
  apply contMDiffAt_subtype_iff.mpr
  exact ((actualBoundaryPivotFill_contDiffOn Gamma normal bounds Z0 R0 h0 P S B).contDiffAt
    ((WC).isOpen.mem_nhds w.property)).contMDiffAt

/-- Native C-infinity into the SAME independently constructed zero
level atlas, not a new charted space on the same set. -/
theorem actualBoundaryPivotZeroSection_contMDiff :
    letI := (B0).chartedSpace
    ContMDiff 𝓘(ℝ,X0) 𝓘(ℝ,HZ) ∞ (fun w : WC↦secZ w) := by
  letI := (B0).chartedSpace
  let hR : ∀z : A0, actualRestrictedKernelMoment Gamma normal bounds S.indices z=0→
      Function.Surjective (actualKernelMomentDifferential Gamma normal S.indices z) := by
    intro z hz
    rw [←actualKernelMoment_fderiv]
    exact actual_original_zero_level_fderiv_surjective Gamma normal Z0 R0 h0 bounds P S hCompact hPrim hCharts z hz
  exact predicateLevelMap_contMDiff (fun x↦(actualContinuousKernelMoment_zero_iff Gamma normal bounds S.indices x).symm)
    (fun z↦actualKernelMomentDifferential Gamma normal S.indices z.val)
    (actualZeroNativeChartFamily Gamma normal bounds S.indices hR)
    (actualZeroNativeCoordinateFamily Gamma normal bounds S.indices hR)
    𝓘(ℝ,X0) (fun w : WC↦secZ w) (actualBoundaryPivotFill_contMDiff_open Gamma normal bounds Z0 R0 h0 P S B)

/-- Genuine inverse chart map into the SAME canonical quotient. -/
theorem actualBoundaryPivotSectionToQuotient_contMDiff :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    ContMDiff 𝓘(ℝ,X0) 𝓘(ℝ,HQ) ∞ (fun w : WC↦(secQ w).val) := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  exact (actualOriginalZeroQuotientProjection_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).comp
    (actualBoundaryPivotZeroSection_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts B)

/-- Actual inverse chart, C-infinity also with its exact open target. -/
theorem actualBoundaryPivotQuotientSection_contMDiff :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    ContMDiff 𝓘(ℝ,X0) 𝓘(ℝ,HQ) ∞ (fun w : WC↦(show VQ from secQ w)) := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  exact (ContMDiff.subtypeVal_comp_iff VQ (fun w : WC↦(show VQ from secQ w))).mp
    (actualBoundaryPivotSectionToQuotient_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B)
end CannasHarness.Chapter29ActualBoundaryPivotSmoothSection
