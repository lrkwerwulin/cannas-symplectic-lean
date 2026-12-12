import CannasHarness.Chapter28ActualOriginalFiberBookChart
import CannasHarness.Chapter29ActualCanonicalBookMixedPartial
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option maxRecDepth 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology TopologicalSpace
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Chapter29ActualCanonicalOriginalFiberBookChart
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


variable {K W Y : Type} [Fintype K] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "C𝒻" => CircleProductModel K𝒻
local notation "F𝒻" => (C𝒻→L[ℝ]ℝ)
local notation "Iʸ" => (𝓘(ℝ,C𝒻).prod 𝓘(ℝ,Y))
local notation "X" => ((K𝒻→Circle)×Y)
local notation "BChart" => actualCanonicalBookMixedPartial Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts B

/-- Combine the same signed affine original split with the actually
constructed reduced book quotient chart, no stipulated book chart,
open window, inverse or pulled-back form. -/
def actualCanonicalOriginalFiberBookChart (hxi : xi∈P) (fiberSplit : (F𝒻×W)≃L[ℝ]Y)
    (sliceFrame : W≃L[ℝ](K→ℂ)) (tag : Kₐ≃K) :
    letI := CSQ
    PartialDiffeomorph Iʸ 𝓘(ℝ,HQ) X Q0 ∞ := by
  letI := CSQ
  exact actualOriginalFiberBookChart fiberSplit sliceFrame tag pc (BChart hxi)

local notation "EOriginalBook" => actualCanonicalOriginalFiberBookChart Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts B

theorem actualCanonicalOriginalFiberBookChart_center (hxi : xi∈P) (fiberSplit : (F𝒻×W)≃L[ℝ]Y)
    (sliceFrame : W≃L[ℝ](K→ℂ)) (tag : Kₐ≃K) (g : K𝒻→Circle) :
    letI := CSQ
    (g,(0:Y))∈(EOriginalBook hxi fiberSplit sliceFrame tag).source ∧
      EOriginalBook hxi fiberSplit sliceFrame tag (g,(0:Y))=BChart hxi (g,pc,0) := by
  letI := CSQ
  exact actualOriginalFiberBookChart_center fiberSplit sliceFrame tag pc (BChart hxi)
    (actualCanonicalMixedModelOpen_contains_full_center Gamma normal bounds Z0 R0 h0 P S B hxi) g

/-- Native evaluation of the SAME actual reduced book form after the
actual chart, on the full original split and with its sign calibrated.
This result supplies the book side of the entire zero-orbit match. -/
theorem actualCanonicalOriginalFiberBookChart_tensor (hxi : xi∈P) (fiberSplit : (F𝒻×W)≃L[ℝ]Y)
    (sliceFrame : W≃L[ℝ](K→ℂ)) (tag : Kₐ≃K)
    (ΩW : W→W→ℝ) (hΩ : ∀ a b,actualStandardSlicePair (sliceFrame a) (sliceFrame b)=ΩW a b)
    (y : X) (u v : C𝒻) (a b : F𝒻×W) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    letI := IMQ
    let CH := EOriginalBook hxi fiberSplit sliceFrame tag
    y∈CH.source →
      let d : (C𝒻×Y)→L[ℝ]HQ := mfderiv Iʸ 𝓘(ℝ,HQ) CH y
      Form.eval₂ (OmegaQ).form (CH y)
        (d (actualStockFreeLeftJet y.1 u,fiberSplit a))
        (d (actualStockFreeLeftJet y.1 v,fiberSplit b))=
        b.1 u-a.1 v+ΩW a.2 b.2 := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  letI := IMQ
  dsimp only
  intro hy
  have hEval (z : Sₘ) (hz : z∈(BChart hxi).source) (u' v' : Vₘ) :=
    actualCanonicalBookMixedPartial_book_tensor Gamma normal bounds Z0 R0 h0 P S
      hCompact q hq hPrim hCharts B hxi (⟨z,hz⟩ : UMₘ) u' v'
  exact actualOriginalFiberBookChart_tensor fiberSplit sliceFrame tag pc (BChart hxi)
    (OmegaQ).form hEval ΩW hΩ y hy u v a b

/-- The native active coordinate character in the fixed pivot marking. -/
def actualCanonicalBookActiveCharacter (i : Kₐ) : (Kₐ→Circle)→*Circle where
  toFun a := a i
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Actual original marked action and the literal book residual action
intertwine on the SAME canonical chart. All collapsed and noncollapsed
directions are included, with the genuine native quotient action. -/
theorem actualCanonicalOriginalFiberBookChart_equivariant
    (hxi : xi∈P) (fiberSplit : (F𝒻×W)≃L[ℝ]Y)
    (sliceFrame : W≃L[ℝ](K→ℂ)) (tag : Kₐ≃K)
    (ρ : (Kₐ→Circle)→*(W≃L[ℝ]W)) (χ : K→(Kₐ→Circle)→*Circle)
    (hχ : ∀i,actualCanonicalBookActiveCharacter Gamma normal bounds P S B i=χ (tag i))
    (hτ : ∀ (h : Kₐ→Circle)(w : W)(k : K),sliceFrame (ρ h w) k=(χ k h:ℂ)*sliceFrame w k)
    (g l : K𝒻→Circle) (h : Kₐ→Circle) (a : F𝒻×W) :
    letI := CSQ
    let CH := EOriginalBook hxi fiberSplit sliceFrame tag
    (g,fiberSplit a)∈CH.source →
      (l*g,fiberSplit (a.1,ρ h a.2))∈CH.source ∧
        CH (l*g,fiberSplit (a.1,ρ h a.2))=resAct (resPhase (l,h)) (CH (g,fiberSplit a)) := by
  letI := CSQ
  dsimp only
  intro hg
  let F := actualOriginalMarkedFiberBookMixed fiberSplit sliceFrame tag pc
  have hf : F (g,fiberSplit a)∈(BChart hxi).source :=
    (actualOriginalFiberBookChart_source fiberSplit sliceFrame tag pc (BChart hxi) _).mp hg
  have hForm : F (l*g,fiberSplit (a.1,ρ h a.2))=stockMixedAct (l,h) (F (g,fiberSplit a)) :=
    actualOriginalMarkedFiberBookMixed_action fiberSplit sliceFrame tag pc ρ χ
      (actualCanonicalBookActiveCharacter Gamma normal bounds P S B) hχ hτ l g h a
  have hEquiv := actualCanonicalBookMixedPartial_equivariant Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts B hxi (l,h) (⟨F (g,fiberSplit a),hf⟩ : UMₘ)
  refine ⟨?_,?_⟩
  · apply (actualOriginalFiberBookChart_source fiberSplit sliceFrame tag pc (BChart hxi) _).mpr
    change F (l*g,fiberSplit (a.1,ρ h a.2))∈(BChart hxi).source
    rw [hForm]
    exact hEquiv.1
  · change BChart hxi (F (l*g,fiberSplit (a.1,ρ h a.2)))=
      resAct (resPhase (l,h)) (BChart hxi (F (g,fiberSplit a)))
    rw [hForm]
    exact hEquiv.2

end CannasHarness.Chapter29ActualCanonicalOriginalFiberBookChart
