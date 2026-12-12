import CannasHarness.Chapter29ActualCanonicalMixedPivotWindows
import CannasHarness.Chapter28ActualBookFiniteMixedPolarTensor
import CannasHarness.Chapter29ActualBoundaryPivotEquivariant
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology TopologicalSpace
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Chapter29ActualCanonicalMixedChartAction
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
local notation "mark" => actualBoundaryPivotResidualMarking Gamma normal bounds P S hCompact q hq hPrim hCharts B
local notation "resAct" => actualResidualTorusAction Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts

/-- The ACTUAL free and active stock phases in the concrete original
pivot order, not a replacement of the original residual torus. -/
def actualCanonicalMixedPivotPhase (a : Gₘ) : Fin n→Circle :=
  fun k↦Sum.elim a.2 a.1 ((splt).symm k)

local notation "pivotPhase" => actualCanonicalMixedPivotPhase Gamma normal bounds P S B

def actualCanonicalMixedResidualPhase (a : Gₘ) : Fin n→Circle := mark (pivotPhase a)

local notation "resPhase" => actualCanonicalMixedResidualPhase Gamma normal bounds P S hCompact q hq hPrim hCharts B

omit [FiniteDimensional ℝ D] in
private theorem actualCanonicalMixedWrite_rotation_reindexed (a : Gₘ) (x : Sₘ) :
    (L).symm (pol (stockMixedAct a x)) = (pivotPhase a) • (L).symm (pol x) := by
  funext k
  exact actualBookMixedPolarWrite_equivariant bc a x ((splt).symm k)

/-- The genuine open in the mixed model is invariant under every
element of the actual entire marked stock product of circles. -/
theorem actualCanonicalMixedModelOpen_invariant (a : Gₘ) (x : UMₘ) :
    stockMixedAct a x.val∈UMₘ := by
  let y : OS := Opens.inclusion (actualPatchWindow_le (IM:=Iₘ) (INM:=𝓘(ℝ,Cₘ)) ePolar ReW) x
  let ya : OS := ⟨stockMixedAct a x.val,y.property⟩
  have hy : (ePolar y : Cₘ)∈ReW :=
    (actualPatchWindow_mem_iff (IM:=Iₘ) (INM:=𝓘(ℝ,Cₘ)) ePolar ReW y).mp x.property
  apply (actualPatchWindow_mem_iff (IM:=Iₘ) (INM:=𝓘(ℝ,Cₘ)) ePolar ReW ya).mpr
  change (L).symm (pol (stockMixedAct a x.val))∈WC
  rw [actualCanonicalMixedWrite_rotation_reindexed Gamma normal bounds P S B a x.val]
  exact (actualBoundaryPivotRotate Gamma normal bounds Z0 R0 h0 P S B (pivotPhase a)
    ⟨(L).symm (pol x.val),hy⟩).property

/-- Exact original equivariance of the SAME native mixed chart, on
the same literal compact reduced quotient atlas and its already
constructed actual residual group. No free-locus restriction. -/
theorem actualCanonicalMixedChart_equivariant (a : Gₘ) (x : UMₘ) :
    letI := CSQ
    let xa : UMₘ := ⟨stockMixedAct a x.val,
      actualCanonicalMixedModelOpen_invariant Gamma normal bounds Z0 R0 h0 P S B a x⟩
    (Eₘ xa).val = resAct (resPhase a) (Eₘ x).val := by
  letI := CSQ
  let xa : UMₘ := ⟨stockMixedAct a x.val,
    actualCanonicalMixedModelOpen_invariant Gamma normal bounds Z0 R0 h0 P S B a x⟩
  let R : UMₘ→VQ := Opens.inclusion
    (actualPatchWindow_le (IM:=𝓘(ℝ,HQ)) (INM:=𝓘(ℝ,Cₘ)) pivotSplitQuotient OC) ∘ Eₘ
  let C : UMₘ→WC := Aq ∘ R
  have hc (z : UMₘ) : (C z).val=(L).symm (pol z.val) := by
    have h := actualCanonicalMixedChart_pivot_readout Gamma normal bounds Z0 R0 h0 P S
      hCompact q hq hPrim hCharts B z
    change L (C z).val=pol z.val at h
    rw [←h,ContinuousLinearEquiv.symm_apply_apply]
  have ht : C xa=actualBoundaryPivotRotate Gamma normal bounds Z0 R0 h0 P S B (pivotPhase a) (C x) := by
    apply Subtype.ext
    change (C xa).val=(pivotPhase a) • (C x).val
    rw [hc xa,hc x]
    exact actualCanonicalMixedWrite_rotation_reindexed Gamma normal bounds P S B a x.val
  have he := congrArg (fun z : WC↦((Aq).symm z:Q0)) ht
  change (((Aq).symm ((Aq) (R xa))):Q0)=_ at he
  rw [Diffeomorph.symm_apply_apply] at he
  change (Eₘ xa).val= (actualBoundaryQuotientSection Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim
    hCharts B (actualBoundaryPivotRotate Gamma normal bounds Z0 R0 h0 P S B (pivotPhase a) (C x))).val at he
  rw [actualBoundaryPivotQuotientSection_equivariant] at he
  have hBase : (actualBoundaryQuotientSection Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    B (C x)).val=(Eₘ x).val := congrArg (Subtype.val : VQ→Q0) ((Aq).symm_apply_apply (R x))
  rw [hBase] at he
  exact he

end CannasHarness.Chapter29ActualCanonicalMixedChartAction
