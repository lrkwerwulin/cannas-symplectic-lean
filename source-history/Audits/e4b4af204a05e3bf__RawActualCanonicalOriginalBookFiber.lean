import CannasHarness.Chapter29ActualCanonicalOriginalFiberBookChart
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option maxRecDepth 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology TopologicalSpace
open scoped Manifold ContDiff BigOperators
namespace RawActualCanonicalOriginalBookFiber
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
open CannasHarness.Chapter28ActualOriginalFiberBookChart
open CannasHarness.Chapter28ActualOriginalFiberBookMixedAffine
open CannasHarness.Chapter28ActualOriginalFiberBookMixedActions
open CannasHarness.Chapter28ActualBookSlicePositiveScale
open CannasHarness.Chapter28ActualMatchedComplexSliceReindex
open CannasHarness.Chapter28ActualBookFreeCoframe
open CannasHarness.Chapter29ActualCanonicalOriginalFiberBookChart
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


local notation "C𝒻" => CircleProductModel K𝒻
local notation "F𝒻" => (C𝒻→L[ℝ]ℝ)
local notation "BChart" => actualCanonicalBookMixedPartial Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts B

local notation "W" => (Kₐ→ℂ)
local notation "Y" => (W×F𝒻)
local notation "AChart" => actualCanonicalOriginalFiberBookChart Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts B
local notation "fs" => ContinuousLinearEquiv.prodComm ℝ F𝒻 W
local notation "fr" => ContinuousLinearEquiv.refl ℝ W
local notation "idx" => Equiv.refl Kₐ

/-- A nontrivially swapped raw original fiber still maps the entire
zero orbit to the actual canonical book center. -/
theorem raw_actual_swapped_book_lands_in_center (hxi : xi∈P) (g : K𝒻→Circle) :
    letI := CSQ
    (g,(0:Y))∈(AChart hxi fs fr idx).source ∧
      AChart hxi fs fr idx (g,(0:Y))=BChart hxi (g,pc,0) := by
  letI := CSQ
  exact actualCanonicalOriginalFiberBookChart_center Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts B hxi fs fr idx g

/-- The true canonical reduced tensor detects complex tangent
directions after the SAME swapped original fiber comparison. -/
theorem raw_actual_swapped_book_complex_pairing (hxi : xi∈P) (g : K𝒻→Circle) (u v : W) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    letI := IMQ
    let C := AChart hxi fs fr idx
    let q0 : (K𝒻→Circle)×Y := (g,0)
    let d : (C𝒻×Y)→L[ℝ]HQ :=
      mfderiv (𝓘(ℝ,C𝒻).prod 𝓘(ℝ,Y)) 𝓘(ℝ,HQ) C q0
    Form.eval₂ (OmegaQ).form (C q0)
      (d (actualStockFreeLeftJet g 0,fs (0,u)))
      (d (actualStockFreeLeftJet g 0,fs (0,v)))=actualStandardSlicePair u v := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  letI := IMQ
  have hC := (raw_actual_swapped_book_lands_in_center Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts B hxi g).1
  have h := actualCanonicalOriginalFiberBookChart_tensor Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts B hxi fs fr idx actualStandardSlicePair (fun _ _↦rfl)
    (g,(0:Y)) 0 0 (0,u) (0,v) hC
  simpa only [zero_apply,sub_zero,zero_add] using h

end RawActualCanonicalOriginalBookFiber

#print axioms CannasHarness.Chapter28ActualOriginalFiberBookChart.actualOriginalFiberBookChart
#print axioms CannasHarness.Chapter28ActualOriginalFiberBookChart.actualOriginalFiberBookChart_source
#print axioms CannasHarness.Chapter28ActualOriginalFiberBookChart.actualOriginalFiberBookChart_center
#print axioms CannasHarness.Chapter28ActualOriginalFiberBookChart.actualOriginalFiberBookChart_tensor
#print axioms CannasHarness.Chapter29ActualCanonicalOriginalFiberBookChart.actualCanonicalOriginalFiberBookChart
#print axioms CannasHarness.Chapter29ActualCanonicalOriginalFiberBookChart.actualCanonicalOriginalFiberBookChart_center
#print axioms CannasHarness.Chapter29ActualCanonicalOriginalFiberBookChart.actualCanonicalOriginalFiberBookChart_tensor
#print axioms CannasHarness.Chapter29ActualCanonicalOriginalFiberBookChart.actualCanonicalBookActiveCharacter
#print axioms CannasHarness.Chapter29ActualCanonicalOriginalFiberBookChart.actualCanonicalOriginalFiberBookChart_equivariant
#print axioms RawActualCanonicalOriginalBookFiber.raw_actual_swapped_book_lands_in_center
#print axioms RawActualCanonicalOriginalBookFiber.raw_actual_swapped_book_complex_pairing
