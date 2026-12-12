import CannasHarness.Chapter29ActualCanonicalBookRelativeSeam
import CannasHarness.Chapter28ActualNativeOpenMomentSeamProperties
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology TopologicalSpace
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Chapter29ActualCanonicalBookComparisonSeams
open CannasHarness.Chapter29ActualCanonicalMixedChartAction
open CannasHarness.Chapter28ActualRelativeMixedIntegerMarking
open CannasHarness.Chapter29ActualCanonicalMixedIntegerPhase
open CannasHarness.Chapter29IntegralBasisCircleMarking
open CannasHarness.Chapter29BookFixedStockAction
open CannasHarness.Chapter29ActualCanonicalMixedFixedMarking
open CannasHarness.Chapter29ActualCanonicalBookRelativeSeam
open CannasHarness.Chapter28ActualNativeOpenMomentSeamProperties
open CannasHarness.Chapter28ActualNativeGlueFromLocalPhaseRepresentatives
open CannasHarness.Chapter28ActualMomentOpenCoverHomeomorphismGlue
open CannasHarness.Chapter28ActualNativeSmoothMomentPhaseGauge
open CannasHarness.Chapter29ActualCanonicalMixedAffineReadout
open CannasHarness.Chapter29ActualBookMarkedDualCoordinates
open CannasHarness.Chapter28ActualNativePhaseFromMarkedMixedChart
open CannasHarness.Chapter28ActualRelativeLocalPhaseGlobalization
open CannasHarness.Chapter28FiniteSquaredRadiusBox
open CannasHarness.Chapter28FiniteComplexRealSlice
open CannasHarness.Chapter28FiniteComplexBoundaryPhase
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29ActualCanonicalMixedPivotWindows
open CannasHarness.Chapter28ActualBookFiniteMixedPolarTensor
open CannasHarness.Chapter28ActualBookStockPolarSignedJet
open CannasHarness.Chapter28ActualBookPolarSymplecticPullback
open CannasHarness.Chapter29ActualBoundaryPivotEquivariant
open CannasHarness.Chapter29ActualBoundaryPivotMarking
open CannasHarness.Chapter29OriginalResidualTorusAction
open CannasHarness.Smooth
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
  {xi : D→L[ℝ]ℝ} (B : ActualBoundaryPivotData (n:=n) Gamma normal bounds P S xi)
local notation "X0" => Fin n→ℂ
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
local notation "mark" => actualBoundaryPivotResidualMarking Gamma normal bounds P S hCompact q hq hPrim hCharts B
local notation "resAct" => actualResidualTorusAction Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts

local notation "BZ" => (actualOriginalNormalPivotData Gamma normal bounds P S hCompact q hq hPrim hCharts).basis
local notation "A0" => actualSelectedNormalCoordinates Gamma normal BZ S.indices
local notation "Ne" => ActualBoundaryNonpivot Gamma normal bounds P S B
local notation "ePi" => actualPivotIndexEquiv B.pivot.index


local notation "PivR" => actualPeriodBasisRealExtension Gamma Z0 R0 h0 B.pivot.basis
local notation "RR" => actualResidualRealBasis Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "rho" => integralBasisCircleMap Gamma Z0 BZ
local notation "Phi" => actualCanonicalMixedPivotPhase Gamma normal bounds P S B
local notation "psi" => actualBookFixedStockAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts


local notation "Tdual" => actualBookMarkedDualCoordinates R0
local notation "actFixed" => actualBookCanonicalFixedMulAction Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts
local notation "νBook" => ((Tdual : (D→L[ℝ]ℝ)→(Fin m→ℝ)) ∘ muQ)
local notation "Iᴺ" => 𝓘(ℝ,HQ)
local notation "Vₛ" => (Fin m→ℝ)
local notation "Tₛ" => (Fin m→Circle)


variable {E M J : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction (Fin m→Circle) M]
local notation "Iᴹ" => 𝓘(ℝ,E)

omit B in
/-- Every genuine native local comparison to the actual canonical
book quotient has actual compatible point-local relative overlap
phases. This discharges that precise global gluing input for the
canonical target, without assuming either a phase or its smoothness.
Existence of the original local comparisons is a remaining step. -/
theorem actualCanonicalBookComparisons_have_localSeamPhases
    (μ : M→Vₛ) (hμ : Continuous μ) (U : J→Set Vₛ) (hU : ∀i,IsOpen (U i))
    (C : ActualMomentOpenComparisons μ νBook U)
    (hF : letI := CSQ
      ∀i,ContMDiff Iᴹ Iᴺ ∞
        (fun x : actualNativeMomentOpen μ hμ (U i) (hU i)↦(C.patch i x:Q0)))
    (hG : letI := CSN
      letI := (B0).chartedSpace
      letI := CSQ
      ∀i,ContMDiff Iᴺ Iᴹ ∞
        (fun y : actualNativeMomentOpen νBook
          ((Tdual).continuous.comp (actualOriginalResidualMoment_contMDiff Gamma normal bounds Z0 R0 h0 P S
            hCompact q hq hPrim hCharts).continuous) (U i) (hU i)↦((C.patch i).symm y:M)))
    (hInv : ∀(a : Tₛ)(x : M),μ (a•x)=μ x)
    (hEq : letI := actFixed
      ∀i (a : Tₛ) (x : M) (hx : μ x∈U i) (hax : μ (a•x)∈U i),
        (C.patch i ⟨a•x,hax⟩:Q0)=a•(C.patch i ⟨x,hx⟩:Q0)) :
    letI := actFixed
    ∀ i j v,v∈((Tdual) '' P)∩(U i∩U j)→
      Nonempty (ActualRelativeLocalPhase νBook (actualOpenMomentTransition μ νBook U C i j)
        ((Tdual) '' P) (U i∩U j) v) := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  letI := actFixed
  let hν : Continuous νBook := (Tdual).continuous.comp
    (actualOriginalResidualMoment_contMDiff Gamma normal bounds Z0 R0 h0 P S
      hCompact q hq hPrim hCharts).continuous
  intro i j v hv
  exact exists_actualCanonicalBookRelativeSeamPhase Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts (actualOpenMomentTransition μ νBook U C i j) (U i∩U j)
    ((hU i).inter (hU j)) v hv
    (actualOpenMomentTransition_contMDiffOn μ νBook hμ hν U hU C hF hG i j)
    (actualOpenMomentTransition_moment_on μ νBook U C i j)
    (fun a y hy↦actualOpenMomentTransition_equivariant_on μ νBook U C hInv hEq i j a y hy)

end CannasHarness.Chapter29ActualCanonicalBookComparisonSeams
