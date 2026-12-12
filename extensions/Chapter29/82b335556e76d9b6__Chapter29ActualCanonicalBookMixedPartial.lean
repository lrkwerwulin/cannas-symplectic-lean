import CannasHarness.Chapter29ActualCanonicalMixedChartAction
import CannasHarness.Chapter29ActualCanonicalMixedChartForm
import CannasHarness.Chapter28ActualBookWholeSignedCoframe
import CannasHarness.Chapter28ActualOpenDiffeomorphAmbient
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option maxRecDepth 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology TopologicalSpace
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Chapter29ActualCanonicalBookMixedPartial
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

/-- Lift the genuinely constructed book chart, unchanged, to the actual
ambient partial diffeomorphism with the SAME quotient atlas, including
every collapsed coordinate and the entire zero-slice orbit. -/
def actualCanonicalBookMixedPartial (hxi : xi∈P) :
    letI := CSQ
    PartialDiffeomorph Iₘ 𝓘(ℝ,HQ) Sₘ Q0 ∞ := by
  letI := CSQ
  exact actualOpenDiffeomorphAmbient UMₘ UQₘ Eₘ
    ⟨(1,pc,0),actualCanonicalMixedModelOpen_contains_full_center Gamma normal bounds Z0 R0 h0 P S B hxi 1⟩

local notation "Book" => actualCanonicalBookMixedPartial Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts B

theorem actualCanonicalBookMixedPartial_apply (hxi : xi∈P) (x : UMₘ) :
    letI := CSQ
    Book hxi x.val=(Eₘ x).val := by
  letI := CSQ
  exact actualOpenDiffeomorphAmbient_apply UMₘ UQₘ Eₘ _ x

/-- The same ambient partial map has the original chart's actual
equivariance, not a new action on the reduced quotient. -/
theorem actualCanonicalBookMixedPartial_equivariant (hxi : xi∈P) (a : Gₘ) (x : UMₘ) :
    letI := CSQ
    stockMixedAct a x.val∈(Book hxi).source ∧
    Book hxi (stockMixedAct a x.val)=resAct (resPhase a) (Book hxi x.val) := by
  letI := CSQ
  let xa : UMₘ := ⟨stockMixedAct a x.val,
    actualCanonicalMixedModelOpen_invariant Gamma normal bounds Z0 R0 h0 P S B a x⟩
  refine ⟨xa.property,?_⟩
  change Book hxi xa.val=resAct (resPhase a) (Book hxi x.val)
  rw [actualCanonicalBookMixedPartial_apply,actualCanonicalBookMixedPartial_apply]
  exact actualCanonicalMixedChart_equivariant Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B a x

/-- The actual original book quotient form evaluated through the
exact ambient partial chart equals its certified full mixed tensor. -/
theorem actualCanonicalBookMixedPartial_book_tensor (hxi : xi∈P) (x : UMₘ) (u v : Vₘ) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    letI := IMQ
    Form.eval₂ (OmegaQ).form (Book hxi x.val)
      (mfderiv Iₘ 𝓘(ℝ,HQ) (Book hxi : Sₘ→Q0) x.val u)
      (mfderiv Iₘ 𝓘(ℝ,HQ) (Book hxi : Sₘ→Q0) x.val v)=
      actualBookMixedNativeTensor x.val u v := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  letI := IMQ
  let f : Sₘ→Q0 := Book hxi
  let j : UMₘ→Sₘ := Subtype.val
  let F : UMₘ→Q0 := fun y↦(Eₘ y).val
  have he : f∘j=F := funext (actualCanonicalBookMixedPartial_apply Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts B hxi)
  have hj : (mfderiv Iₘ Iₘ j x : Vₘ→L[ℝ]Vₘ)=ContinuousLinearMap.id ℝ Vₘ := by
    letI : ChartedSpace Vₘ Sₘ :=
      inferInstanceAs (ChartedSpace (ModelProd (CircleProductModel K𝒻) Hₘ) Sₘ)
    have h := actualNativeOpenSubtype_mfderiv (E:=Vₘ) (M:=Sₘ) UMₘ x
    rwa [modelWithCornersSelf_prod] at h
  let d : Vₘ→L[ℝ]HQ := mfderiv Iₘ 𝓘(ℝ,HQ) f x.val
  let dj : Vₘ→L[ℝ]Vₘ := mfderiv Iₘ Iₘ j x
  have hD : (mfderiv Iₘ 𝓘(ℝ,HQ) F x : Vₘ→L[ℝ]HQ)=d := by
    rw [←he]
    have hh : (mfderiv Iₘ 𝓘(ℝ,HQ) (f∘j) x : Vₘ→L[ℝ]HQ)=d.comp dj :=
      mfderiv_comp x ((Book hxi).mdifferentiableAt (by simp) x.property)
        ((contMDiff_subtype_val (I:=Iₘ) (U:=UMₘ) (n:=∞)).mdifferentiableAt (by simp))
    have hji : dj=ContinuousLinearMap.id ℝ Vₘ := hj
    exact hh.trans ((congrArg (fun J : Vₘ→L[ℝ]Vₘ↦d.comp J) hji).trans (ContinuousLinearMap.comp_id d))
  change Form.eval₂ (OmegaQ).form (f x.val) (d u) (d v)=_
  rw [←hD,show f x.val=F x from congrFun he x]
  exact actualCanonicalMixedChart_book_form_eval Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B x u v

end CannasHarness.Chapter29ActualCanonicalBookMixedPartial
