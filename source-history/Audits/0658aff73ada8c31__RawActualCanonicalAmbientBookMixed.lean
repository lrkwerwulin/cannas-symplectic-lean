import CannasHarness.Chapter29ActualCanonicalBookMixedPartial
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology TopologicalSpace
open scoped Manifold ContDiff BigOperators
namespace RawActualCanonicalAmbientBookMixed
open CannasHarness.Chapter29ActualCanonicalMixedChartForm
open CannasHarness.Chapter29ActualCanonicalMixedChartAction
open CannasHarness.Chapter29ActualCanonicalMixedPivotWindows
open CannasHarness.Chapter28ActualBookFiniteMixedPolarTensor
open CannasHarness.Chapter28ActualBookStockPolarSignedJet
open CannasHarness.Chapter28ActualBookPolarSymplecticPullback
open CannasHarness.Chapter29ActualBoundaryPivotSymplectic
open CannasHarness.Chapter29BookResidualNormalization
open CannasHarness.Chapter28ActualNativeLocalFormTransport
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
open CannasHarness.Chapter29ActualCanonicalBookMixedPartial
open CannasHarness.Chapter28ActualBookWholeSignedCoframe
open CannasHarness.Chapter29ActualCanonicalMixedChartAction
open CannasHarness.Chapter29OriginalResidualTorusAction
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



local notation "BChart" => actualCanonicalBookMixedPartial Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts B

/-- The ambient native derivative on a collapsed orbit still sees the
exact nontrivial book tensor in all active directions. -/
theorem raw_ambient_mixed_center_tensor (hxi : xi∈P)
    (t : K𝒻→Circle) (a b : Kₐ→ℂ) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    letI := IMQ
    let y : Sₘ := (t,actualCanonicalMixedFreeCenter Gamma normal bounds P S B,0)
    let d : Vₘ→L[ℝ]HQ := mfderiv Iₘ 𝓘(ℝ,HQ) (BChart hxi : Sₘ→Q0) y
    Form.eval₂ (OmegaQ).form (BChart hxi y) (d (0,0,a)) (d (0,0,b)) =
      ∑i : Kₐ,(2*Real.pi)⁻¹*complexCoordinateArea (a i) (b i) := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  letI := IMQ
  let x : UMₘ := ⟨(t,actualCanonicalMixedFreeCenter Gamma normal bounds P S B,0),
    actualCanonicalMixedModelOpen_contains_full_center Gamma normal bounds Z0 R0 h0 P S B hxi t⟩
  have h := actualCanonicalBookMixedPartial_book_tensor Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts B hxi x (0,0,a) (0,0,b)
  exact h.trans (by simp only [actualBookMixedNativeTensor,Pi.zero_apply,mul_zero,zero_mul,sub_zero,
    Finset.sum_const_zero,add_zero])

/-- Every fully collapsed original active phase fixes this genuine native
book center under the actual residual action by equivariance. -/
theorem raw_ambient_collapsed_active_phase (hxi : xi∈P)
    (t : K𝒻→Circle) (a : Kₐ→Circle) :
    letI := CSQ
    let y : Sₘ := (t,actualCanonicalMixedFreeCenter Gamma normal bounds P S B,0)
    actualResidualTorusAction Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
      (actualCanonicalMixedResidualPhase Gamma normal bounds P S hCompact q hq hPrim hCharts B (1,a))
      (BChart hxi y)=BChart hxi y := by
  letI := CSQ
  let x : UMₘ := ⟨(t,actualCanonicalMixedFreeCenter Gamma normal bounds P S B,0),
    actualCanonicalMixedModelOpen_contains_full_center Gamma normal bounds Z0 R0 h0 P S B hxi t⟩
  have h := (actualCanonicalBookMixedPartial_equivariant Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts B hxi (1,a) x).2
  have hAct : stockMixedAct (1,a) x.val=x.val := by
    change (1*t,(x.val.2.1,fun i↦(a i:ℂ)*(0:ℂ)))=x.val
    simp [x]
    rfl
  rw [hAct] at h
  exact h.symm

end RawActualCanonicalAmbientBookMixed

namespace RawActualOpenDiffeomorphAmbient
open CannasHarness.Chapter28ActualOpenDiffeomorphAmbient

def actualMiddle : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-1) 1,isOpen_Ioo⟩
def actualMiddle0 : actualMiddle := ⟨0,by constructor <;> norm_num⟩
def actualMiddleHalf : actualMiddle := ⟨(1/2:ℝ),by constructor <;> norm_num⟩

theorem raw_ambient_open_inclusion_calc :
    actualOpenDiffeomorphAmbient actualMiddle actualMiddle (Diffeomorph.refl (𝓘(ℝ,ℝ)) actualMiddle (∞:ℕ∞ω)) actualMiddle0
      (1/2:ℝ)=1/2 :=
  actualOpenDiffeomorphAmbient_apply actualMiddle actualMiddle (Diffeomorph.refl (𝓘(ℝ,ℝ)) actualMiddle (∞:ℕ∞ω)) actualMiddle0 actualMiddleHalf

end RawActualOpenDiffeomorphAmbient

#print axioms CannasHarness.Chapter28ActualOpenDiffeomorphAmbient.actualOpenDiffeomorphAmbient
#print axioms CannasHarness.Chapter28ActualOpenDiffeomorphAmbient.actualOpenDiffeomorphAmbient_apply
#print axioms CannasHarness.Chapter28ActualOpenDiffeomorphAmbient.actualOpenDiffeomorphAmbient_symm_apply
#print axioms CannasHarness.Chapter29ActualCanonicalBookMixedPartial.actualCanonicalBookMixedPartial
#print axioms CannasHarness.Chapter29ActualCanonicalBookMixedPartial.actualCanonicalBookMixedPartial_apply
#print axioms CannasHarness.Chapter29ActualCanonicalBookMixedPartial.actualCanonicalBookMixedPartial_equivariant
#print axioms CannasHarness.Chapter29ActualCanonicalBookMixedPartial.actualCanonicalBookMixedPartial_book_tensor
#print axioms RawActualCanonicalAmbientBookMixed.raw_ambient_mixed_center_tensor
#print axioms RawActualCanonicalAmbientBookMixed.raw_ambient_collapsed_active_phase
#print axioms RawActualOpenDiffeomorphAmbient.raw_ambient_open_inclusion_calc
