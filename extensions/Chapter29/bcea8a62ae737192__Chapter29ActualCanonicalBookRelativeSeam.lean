import CannasHarness.Chapter29ActualCanonicalMixedFixedMarking
import CannasHarness.Chapter29ActualCanonicalMixedAffineReadout
import CannasHarness.Chapter28ActualNativePhaseFromMarkedMixedChart
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology TopologicalSpace Function
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Chapter29ActualCanonicalBookRelativeSeam
open CannasHarness.Chapter29ActualCanonicalMixedChartAction
open CannasHarness.Chapter28ActualRelativeMixedIntegerMarking
open CannasHarness.Chapter29ActualCanonicalMixedIntegerPhase
open CannasHarness.Chapter29IntegralBasisCircleMarking
open CannasHarness.Chapter29BookFixedStockAction
open CannasHarness.Chapter29ActualCanonicalMixedFixedMarking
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

omit B in
/-- Every actual smooth equivariant moment-preserving seam in the
canonical book quotient has a relative smooth point-local phase in
the fixed original torus. All true mixed chart, signed finite
marking, chosen pivots, exact affine readout, and compact saturation
data are derived internally from original polytope geometry. -/
theorem exists_actualCanonicalBookRelativeSeamPhase
    (f : Q0→Q0) (Ov : Set Vₛ) (hO : IsOpen Ov) (v : Vₛ)
    (hv : v∈(Tdual '' P)∩Ov)
    (hf : letI := CSQ
      ContMDiffOn Iᴺ Iᴺ ∞ f (νBook ⁻¹' Ov))
    (hMom : ∀y,νBook y∈Ov→νBook (f y)=νBook y)
    (hEq : letI := actFixed
      ∀(a : Tₛ)(y : Q0),νBook y∈Ov→f (a•y)=a•f y) :
    letI := actFixed
    Nonempty (ActualRelativeLocalPhase νBook f (Tdual '' P) Ov v) := by
  classical
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  letI := actFixed
  letI := actualOriginalZeroQuotientCompactSpace Gamma normal bounds Z0 P S hCompact
  let ξ : D→L[ℝ]ℝ := (Tdual).symm v
  have hξ : ξ∈P := by
    obtain ⟨u,hu,hval⟩ := hv.1
    change Tdual u=v at hval
    change (Tdual).symm v∈P
    rwa [←hval,ContinuousLinearEquiv.symm_apply_apply]
  let B : ActualBoundaryPivotData (n:=n) Gamma normal bounds P S ξ :=
    actualBoundaryPivots Gamma normal bounds P S hCompact hPrim hCharts ξ hξ
  let hN := actualOriginalResidualMoment_contMDiff Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts
  have hν : Continuous νBook := (Tdual).continuous.comp hN.continuous
  have hS : Tdual '' P⊆range νBook := by
    rintro _ ⟨z,hz,rfl⟩
    have hg : z∈range muQ := (actualOriginalResidualMoment_image Gamma normal bounds Z0 R0 h0 P S
      hCompact q hq hPrim hCharts).symm ▸ hz
    obtain ⟨y,hy⟩ := hg
    exact ⟨y,congrArg Tdual hy⟩
  have hFibre : νBook ⁻¹' ({v}:Set Vₛ)⊆
      actualCanonicalMixedQuotientOpen Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B := by
    intro y hy
    have hy' : (Tdual (muQ y))∈({v} : Set Vₛ) := hy
    have hyBook : Tdual (muQ y)=v := mem_singleton_iff.mp hy'
    apply actualCanonicalMixedQuotientOpen_contains_fiber Gamma normal bounds Z0 R0 h0 P S
      hCompact q hq hPrim hCharts B hξ
    exact (Tdual).injective (hyBook.trans ((Tdual).apply_symm_apply v).symm)
  have hInv (t : Tₛ) (y : Q0) : νBook (t•y)=νBook y :=
    congrArg Tdual (actualBookCanonicalFixed_moment_invariant Gamma normal bounds Z0 R0 h0 P S
      hCompact q hq hPrim hCharts t y)
  let C := actualCanonicalMixedBaseLinear Gamma normal bounds P S B R0
  let c := actualCanonicalMixedBaseOffset Gamma normal bounds P S B
  let BZ₀ := actualCanonicalMixedFixedIntegerMatrix Gamma normal bounds Z0 P S B
  have hC : Injective C := actualCanonicalMixedBaseLinear_injective Gamma normal bounds Z0 R0 h0 P S B R0
  have hCenter := actualCanonicalMixedBase_at_center Gamma normal bounds P S B R0
  change C (Tdual ξ)+c=(actualCanonicalMixedFreeCenter Gamma normal bounds P S B,0) at hCenter
  have hCenter' : C v+c=(actualCanonicalMixedFreeCenter Gamma normal bounds P S B,0) :=
    (congrArg (fun a : Vₛ↦C a+c) ((Tdual).apply_symm_apply v)).symm.trans hCenter
  exact exists_actualNativeRelativePhase_of_markedMixedChart
    (actualCanonicalMixedChart Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B)
    νBook hν f (Tdual '' P) Ov v hS hO hv.2 hFibre hf hMom hInv hEq BZ₀
    (fun a p↦actualCanonicalMixedModelOpen_invariant Gamma normal bounds Z0 R0 h0 P S B a p)
    (fun a p↦actualCanonicalMixedChart_fixed_equivariant Gamma normal bounds Z0 R0 h0 P S
      hCompact q hq hPrim hCharts B a p)
    C hC c (actualCanonicalMixedFreeCenter Gamma normal bounds P S B) hCenter'
    (actualCanonicalMixedModelOpen_contains_full_center Gamma normal bounds Z0 R0 h0 P S B hξ)
    (actualCanonicalMixedChart_affine_readout Gamma normal bounds Z0 R0 h0 P S
      hCompact q hq hPrim hCharts B R0)

end CannasHarness.Chapter29ActualCanonicalBookRelativeSeam
