import CannasHarness.Chapter29ActualCanonicalMixedPivotWindows
import CannasHarness.Chapter29ActualBookMarkedDualCoordinates
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology TopologicalSpace Function
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Chapter29ActualCanonicalMixedAffineReadout
open CannasHarness.Chapter29ActualCanonicalMixedPivotWindows
open CannasHarness.Chapter29ActualBookMarkedDualCoordinates
open CannasHarness.Chapter28FiniteComplexRealSlice
open CannasHarness.Chapter28FiniteComplexBoundaryPhase
open CannasHarness.Chapter28FiniteSquaredRadiusBox
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29ActiveRealNormalKernel
open CannasHarness.Chapter28ActualBookPolarSymplecticPullback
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


variable {J : Type 0} (R : Basis J ℝ D)
local notation "Tdual" => actualBookMarkedDualCoordinates R
local notation "Dₘ" => RadiusProduct Kₐ (K𝒻→ℝ)
local notation "v_k" => (fun k : Fin n↦(normal (B.pivot.index k).val).val)
local notation "PivR" => actualPeriodBasisRealExtension Gamma Z0 R0 h0 B.pivot.basis

/-- Literal linear part of the affine change from the SAME book
moment covector to free momenta and active square radii. The active
factor has the genuine negative coefficient -2. -/
def actualCanonicalMixedBaseLinear : (J→ℝ)→L[ℝ]Dₘ :=
  (ContinuousLinearMap.pi (fun j : K𝒻↦
    (ContinuousLinearMap.apply ℝ ℝ (v_k j.val)).comp ((Tdual).symm : (J→ℝ)→L[ℝ](D→L[ℝ]ℝ)))).prod
  (ContinuousLinearMap.pi (fun i : Kₐ↦(-2:ℝ) •
    (ContinuousLinearMap.apply ℝ ℝ (v_k i.val)).comp ((Tdual).symm : (J→ℝ)→L[ℝ](D→L[ℝ]ℝ))))

def actualCanonicalMixedBaseOffset : Dₘ :=
  (0,fun i↦2*bounds (B.pivot.index i.val).val)

local notation "Aₘ" => actualCanonicalMixedBaseLinear Gamma normal bounds P S B R
local notation "cₘ" => actualCanonicalMixedBaseOffset Gamma normal bounds P S B

include Z0 R0 h0 in
theorem actualCanonicalMixedBaseLinear_injective : Injective Aₘ := by
  intro a b hab
  apply (Tdual).symm.injective
  have e : ((Tdual).symm a).toLinearMap=((Tdual).symm b).toLinearMap := (PivR).ext (by
    intro k
    have hv : v_k k=(PivR) k := (congrArg Subtype.val (B.pivot.normal_value k)).trans
      (actualPeriodBasisRealExtension_value Gamma Z0 R0 h0 B.pivot.basis k).symm
    by_cases h : k∈A
    · let i : Kₐ := ⟨k,h⟩
      have hh := congrArg (fun z : Dₘ↦z.2 i) hab
      change (-2:ℝ)*(Tdual).symm a (v_k k)=(-2:ℝ)*(Tdual).symm b (v_k k) at hh
      rw [hv] at hh
      exact mul_left_cancel₀ (by norm_num : (-2:ℝ)≠0) hh
    · let j : K𝒻 := ⟨k,h⟩
      have hh := congrArg (fun z : Dₘ↦z.1 j) hab
      change (Tdual).symm a (v_k k)=(Tdual).symm b (v_k k) at hh
      rwa [hv] at hh)
  exact ContinuousLinearMap.ext (fun x↦DFunLike.congr_fun e x)

/-- Evaluating at the original current moment covector gives the
center of the free chart and literal simultaneous zero coordinates. -/
theorem actualCanonicalMixedBase_at_center :
    Aₘ (Tdual xi)+cₘ=(actualCanonicalMixedFreeCenter Gamma normal bounds P S B,0) := by
  have hD := (Tdual).symm_apply_apply xi
  apply Prod.ext
  · funext j
    change (Tdual).symm (Tdual xi) (v_k j.val)+0=xi (v_k j.val)
    rw [hD,add_zero]
  · funext i
    change (-2:ℝ)*(Tdual).symm (Tdual xi) (v_k i.val)+2*bounds (B.pivot.index i.val).val=0
    rw [hD]
    have h : xi (v_k i.val)=bounds (B.pivot.index i.val).val := i.property
    rw [h]
    ring

/-- The true canonical mixed model moment coordinates are EXACTLY
the affine image of the unchanged original book covector at every
point of the actual chart, including simultaneous collapsed walls. -/
theorem actualCanonicalMixedChart_affine_readout (p : UMₘ) :
    letI := CSQ
    finiteComplexSquaredRadius p.val.2=Aₘ (Tdual (muQ (Eₘ p).val))+cₘ := by
  letI := CSQ
  have hD := (Tdual).symm_apply_apply (muQ (Eₘ p).val)
  apply Prod.ext
  · funext j
    change p.val.2.1 j=(Tdual).symm (Tdual (muQ (Eₘ p).val)) (v_k j.val)+0
    rw [hD,add_zero]
    exact (actualCanonicalMixedChart_free_moment Gamma normal bounds Z0 R0 h0 P S
      hCompact q hq hPrim hCharts B p j).symm
  · funext i
    change ‖p.val.2.2 i‖^2=(-2:ℝ)*(Tdual).symm (Tdual (muQ (Eₘ p).val)) (v_k i.val)+
      2*bounds (B.pivot.index i.val).val
    rw [hD,←Complex.normSq_eq_norm_sq,actualCanonicalMixedChart_active_moment Gamma normal bounds
      Z0 R0 h0 P S hCompact q hq hPrim hCharts B p i]
    ring

end CannasHarness.Chapter29ActualCanonicalMixedAffineReadout
