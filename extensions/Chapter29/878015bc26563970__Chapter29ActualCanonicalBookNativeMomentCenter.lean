import CannasHarness.Chapter29ActualCanonicalBookMixedPartial
import CannasHarness.Chapter29ActualCanonicalMixedAffineReadout
import CannasHarness.Chapter29BookFixedStockAction
import CannasHarness.Chapter28ActualStockNativePeriodMomentCone
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 5500000
set_option maxRecDepth 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology TopologicalSpace
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Chapter29ActualCanonicalBookNativeMomentCenter
open CannasHarness.Chapter29ActualCanonicalMixedPivotWindows
open CannasHarness.Chapter28ActualBookFiniteMixedPolarTensor
open CannasHarness.Chapter28ActualBookStockPolarSignedJet
open CannasHarness.Chapter28ActualBookPolarSymplecticPullback
open CannasHarness.Chapter29ActualBoundaryPivotEquivariant
open CannasHarness.Chapter29ActualBoundaryPivotMarking
open CannasHarness.Chapter29OriginalResidualTorusAction
open CannasHarness.Smooth
open CannasHarness.Chapter29BookResidualNormalization
open CannasHarness.Chapter28ActualNativeLocalFormTransport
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
open CannasHarness.Chapter28ActualBookWholeSignedCoframe
open CannasHarness.Chapter28ActualOpenDiffeomorphAmbient
open CannasHarness.Chapter29ActualCanonicalMixedPivotWindows
open CannasHarness.Chapter29ActualCanonicalMixedChartForm
open CannasHarness.Chapter29ActualCanonicalMixedChartAction
open CannasHarness.Chapter29ActualCanonicalBookMixedPartial
open CannasHarness.Chapter29ActualCanonicalMixedAffineReadout
open CannasHarness.Chapter28FiniteComplexBoundaryPhase
open CannasHarness.Chapter29ActualBookMarkedDualCoordinates
open CannasHarness.Chapter29BookFixedStockAction
open CannasHarness.Chapter28ActualStockNativePeriodMomentCone
open CannasHarness.Chapter28ActualStockStabilizerNativeKernel
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter29IntegralBasisCircleMarking
variable {D I : Type 0} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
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
local notation "levWindow" => actualBoundaryLevelWindow Gamma normal bounds P S B
local notation "O" => actualBoundaryAmbientNonzeroWindow Gamma normal bounds P S B
local notation "V" => actualBoundaryQuotientWindow Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
local notation "WC" => actualBoundaryPivotComplexOpens Gamma normal bounds Z0 R0 h0 P S B
local notation "VQ" => actualBoundaryPivotQuotientOpens Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
local notation "readQ" => actualBoundaryQuotientRead Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
local notation "Echart" => actualBoundaryPivotQuotientHomeomorph Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B

local notation "muQ" => actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "Aq" => (actualBoundaryPivotQuotientDiffeomorph Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B)

local notation "A" => actualCanonicalActivePivotIndices Gamma normal bounds P S B
local notation "Kₐ" => ↥A
local notation "K𝒻" => ↥(Aᶜ : Set (Fin n))
local instance activePivotFiniteType : Fintype Kₐ := Fintype.ofFinite _
local instance freePivotFiniteType : Fintype K𝒻 := Fintype.ofFinite _
local notation "Cₘ" => ((Kₐ⊕K𝒻)→ℂ)
local notation "Sₘ" => StockMixedCell Kₐ K𝒻
local notation "Hₘ" => ((K𝒻→ℝ)×(Kₐ→ℂ))
local notation "Vₘ" => (CircleProductModel K𝒻×Hₘ)
local notation "Iₘ" => (𝓘(ℝ,CircleProductModel K𝒻).prod 𝓘(ℝ,Hₘ))
local instance freeStockAtlas : ChartedSpace (CircleProductModel K𝒻) (K𝒻→Circle) :=
  standardCircleProductChartedSpace K𝒻
local notation "splt" => actualCanonicalPivotSplit Gamma normal bounds P S B
local notation "bc" => actualCanonicalMixedFreeBounds Gamma normal bounds P S B
local notation "L" => actualComplexCoordinateReindex (splt).symm
local notation "ReW" => actualLinearImageOpen L WC
local notation "OC" => bookMixedPolarComplexDomain (I:=Kₐ) (J:=K𝒻)
local notation "OS" => bookMixedPolarFreeDomain (I:=Kₐ) bc
local notation "ePolar" => bookMixedPolarDiffeomorph (I:=Kₐ) bc
local notation "pivotSplitQuotient" => actualCanonicalReindexedPivotDiffeomorph Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts B
local notation "UMₘ" => actualCanonicalMixedModelOpen Gamma normal bounds Z0 R0 h0 P S B
local notation "Eₘ" => actualCanonicalMixedChart Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
local notation "IMQ" => actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "OmegaQ" => actualBookReducedSymplecticForm Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "qMap" => (pi0 ∘ (fun w : WC↦actualBoundaryPivotZeroSection Gamma normal bounds Z0 R0 h0 P S B w))

local notation "Gₘ" => StockMixedGroup Kₐ K𝒻
local notation "pol" => actualBookMixedPolarWrite bc
local notation "M₀" => actualBoundaryPivotMoment Gamma normal bounds Z0 R0 h0 P S B
local notation "resPhase" => actualCanonicalMixedResidualPhase Gamma normal bounds P S hCompact q hq hPrim hCharts B
local notation "mark" => actualBoundaryPivotResidualMarking Gamma normal bounds P S hCompact q hq hPrim hCharts B
local notation "resAct" => actualResidualTorusAction Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts


local notation "UQₘ" => actualCanonicalMixedQuotientOpen Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts B
local notation "pc" => actualCanonicalMixedFreeCenter Gamma normal bounds P S B



local notation "BChart" => actualCanonicalBookMixedPartial Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts B
local notation "Aₘ" => actualCanonicalMixedBaseLinear Gamma normal bounds P S B R0
local notation "cₘ" => actualCanonicalMixedBaseOffset Gamma normal bounds P S B
local notation "Tdual" => actualBookMarkedDualCoordinates R0
local notation "muStock" => actualBookFixedStockMoment Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts

/-- The literal center (free phases arbitrary, all active complex
coordinates zero) of the same canonical mixed-native quotient
chart has EXACTLY the prescribed book covector. -/
theorem actualCanonicalBookMixedPartial_moment_center (hxi : xi∈P) (g : K𝒻→Circle) :
    letI := CSQ
    muQ (BChart hxi (g,pc,0))=xi := by
  letI := CSQ
  let y : UMₘ := ⟨(g,pc,0),
    actualCanonicalMixedModelOpen_contains_full_center Gamma normal bounds Z0 R0 h0 P S B hxi g⟩
  have hY : BChart hxi (g,pc,0)=(Eₘ y).val :=
    actualCanonicalBookMixedPartial_apply Gamma normal bounds Z0 R0 h0 P S
      hCompact q hq hPrim hCharts B hxi y
  have hRadius : finiteComplexSquaredRadius y.val.2=(pc,0) := by
    apply Prod.ext
    · rfl
    · funext i
      change ‖(0:ℂ)‖^2=0
      simp
  rw [hY]
  apply (Tdual).injective
  apply actualCanonicalMixedBaseLinear_injective Gamma normal bounds Z0 R0 h0 P S B R0
  apply add_right_cancel (b:=cₘ)
  exact (actualCanonicalMixedChart_affine_readout Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts B R0 y).symm.trans
      (hRadius.trans (actualCanonicalMixedBase_at_center Gamma normal bounds P S B R0).symm)

/-- Same center normalization in the entire actual fixed stock
native Lie dual, with the original period-one generator. -/
theorem actualCanonicalBookMixedPartial_native_center_eval (hxi : xi∈P) (g : K𝒻→Circle) (v : D) :
    letI := CSQ
    muStock (BChart hxi (g,pc,0)) (fixedBookStockGenerator R0 v)=xi v := by
  letI := CSQ
  rw [actualBookFixedStockMoment_calibration Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts,
    actualCanonicalBookMixedPartial_moment_center Gamma normal bounds Z0 R0 h0 P S
      hCompact q hq hPrim hCharts B hxi g]

omit [FiniteDimensional ℝ D] in
/-- The fixed book stock generator really is the differential of
the period-one stock exponential, transported by the same
original basis. No independently chosen Lie coordinates. -/
theorem actualFixedBookStockGenerator_periodization (v : D) :
    fixedBookStockGenerator R0 v=actualStockPeriodExponentialJet (R0.equivFun v) := by
  letI := standardCircleProductChartedSpace (Fin m)
  let γ := actualOriginalStockCircleLine (R0.equivFun v)
  have hγ : fixedBookStockExp R0 v=γ := by
    funext t i
    change Circle.exp (2*Real.pi*t*R0.coord i v)=Circle.exp (2*Real.pi*(t*R0.equivFun v i))
    rw [show R0.equivFun v i=R0.coord i v from rfl]
    congr 1
    ring
  unfold fixedBookStockGenerator
  rw [hγ]
  have h := (actualOriginalStockCircleLine_hasJet (R0.equivFun v)).mfderiv
  refine (congrArg (fun T : ℝ→L[ℝ]CircleProductModel (Fin m)↦T 1) h).trans ?_
  change (1:ℝ) • actualStockPeriodExponentialJet (R0.equivFun v)=_
  exact one_smul _ _

end CannasHarness.Chapter29ActualCanonicalBookNativeMomentCenter
