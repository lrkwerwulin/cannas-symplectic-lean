import CannasHarness.Chapter29ActualBoundaryPivotSmoothSection
import CannasHarness.Chapter29ActualBoundarySmoothGaugeRead
import CannasHarness.Chapter29OriginalZeroNativeSubmersion
import Mathlib.Geometry.Manifold.Diffeomorph
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29ActualBoundaryPivotDiffeomorph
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
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma P p))
  {xi : D→L[ℝ]ℝ} (B : ActualBoundaryPivotData (n:=n) Gamma normal bounds P S xi)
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
local notation "U" => actualBoundaryLevelWindow Gamma normal bounds P S B
local notation "O" => actualBoundaryAmbientNonzeroWindow Gamma normal bounds P S B
local notation "f" => actualBoundaryAmbientGaugeRead Gamma normal bounds P S B
local notation "V" => actualBoundaryQuotientWindow Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
local notation "WC" => actualBoundaryPivotComplexOpens Gamma normal bounds Z0 R0 h0 P S B
local notation "VQ" => actualBoundaryPivotQuotientOpens Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
local notation "readQ" => actualBoundaryQuotientRead Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
local notation "Echart" => actualBoundaryPivotQuotientHomeomorph Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B

/-- The literal previously constructed quotient readout is smooth;
the proof uses actual principal local sections, not the existence of
a continuous global lift or an alternative quotient atlas. -/
theorem actualBoundaryQuotientRead_contMDiff_ambient :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    ContMDiff 𝓘(ℝ,HQ) 𝓘(ℝ,X0) ∞ (fun b : VQ↦(readQ b).val) := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  have hF : ContMDiffOn 𝓘(ℝ,HZ) 𝓘(ℝ,X0) ∞ (fun z : Z↦f z.val) U :=
    (actualBoundaryAmbientGaugeRead_contDiffOn Gamma normal bounds P S B).contMDiffOn.comp
      (actualOriginalZeroInclusion_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts).contMDiffOn
      (fun _ hz↦hz)
  intro b
  obtain ⟨A,hA,hb,s,hs,hpi⟩ := actualOriginalZero_local_section_at Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts b.val
  have hS : ContMDiffAt 𝓘(ℝ,HQ) 𝓘(ℝ,HZ) ∞ (fun y : VQ↦s y.val) b :=
    contMDiffAt_subtype_iff.mpr (hs.contMDiffAt (hA.mem_nhds hb))
  have hmem (y : VQ) (hy : y.val∈A) : pi0 (s y.val)∈V := (hpi y.val hy).symm ▸ y.property
  have hZ : s b.val∈U :=
    (actualBoundaryQuotientWindow_preimage_mem Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B (s b.val)).mp
      (hmem b hb)
  have hf := (hF.contMDiffAt ((actualBoundaryLevelWindow_open Gamma normal bounds P S B).mem_nhds hZ)).comp b hS
  have hE : (fun y : VQ↦(readQ y).val)=ᶠ[𝓝 b](fun y : VQ↦f (s y.val).val) := by
    filter_upwards [(hA.preimage (continuous_subtype_val : Continuous (Subtype.val : VQ→Q0))).mem_nhds hb] with y hy
    let z : pi0 ⁻¹' V := ⟨s y.val,hmem y hy⟩
    have hz : (V).restrictPreimage pi0 z=y := Subtype.ext (hpi y.val hy)
    have hread := actualBoundaryQuotientRead_projection Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B z
    rw [hz] at hread
    exact (congrArg Subtype.val hread).trans
      (actualBoundaryPivotGaugeRead_ambient Gamma normal bounds Z0 R0 h0 P S B
        (actualBoundaryLevelWindowFromPreimage Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B z))
  exact hf.congr_of_eventuallyEq hE

theorem actualBoundaryQuotientRead_contMDiff :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    ContMDiff 𝓘(ℝ,HQ) 𝓘(ℝ,X0) ∞ (fun b : VQ↦(show WC from readQ b)) := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  exact (ContMDiff.subtypeVal_comp_iff WC (fun b : VQ↦(show WC from readQ b))).mp
    (actualBoundaryQuotientRead_contMDiff_ambient Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B)

/-- The SAME native topological pivot chart is an ACTUAL C-infinity
diffeomorphism, in the SAME original quotient atlas, including all
vanishing-pivot points. No changed topology or supplied inverse. -/
def actualBoundaryPivotQuotientDiffeomorph :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    VQ ≃ₘ⟮𝓘(ℝ,HQ),𝓘(ℝ,X0)⟯ WC := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  refine ⟨(Echart).toEquiv,?_ ,?_⟩
  · exact actualBoundaryQuotientRead_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
  · exact actualBoundaryPivotQuotientSection_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B

theorem actualBoundaryPivotQuotientDiffeomorph_homeomorph :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    (actualBoundaryPivotQuotientDiffeomorph Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B).toHomeomorph=
      Echart := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  ext b
  rfl
end CannasHarness.Chapter29ActualBoundaryPivotDiffeomorph
