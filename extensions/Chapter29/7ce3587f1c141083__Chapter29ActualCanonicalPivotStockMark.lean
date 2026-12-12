import CannasHarness.Chapter29ActualCanonicalMixedFixedMarking
import CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology TopologicalSpace
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Chapter29ActualCanonicalPivotStockMark
open CannasHarness.Chapter29ActualCanonicalMixedChartAction
open CannasHarness.Chapter28ActualRelativeMixedIntegerMarking
open CannasHarness.Chapter29ActualCanonicalMixedIntegerPhase
open CannasHarness.Chapter29IntegralBasisCircleMarking
open CannasHarness.Chapter29BookFixedStockAction
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29ActiveRealNormalKernel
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
open CannasHarness.Chapter29ActualCanonicalMixedFixedMarking
open CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions
open CannasHarness.Chapter28ActualMarkedIntegerBasisTorusEquivalence
open CannasHarness.Chapter28ActualStockIntegerBasisRealification
open CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit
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


local notation "Jₐ" => Kₐ
local notation "J𝒻" => K𝒻
local notation "𝒥" => (Jₐ⊕J𝒻)
local notation "Tₛ" => (Fin m→Circle)
local notation "matX" => actualCanonicalMixedFixedIntegerMatrix Gamma normal bounds Z0 P S B
local instance pivotSumDecidable : DecidableEq 𝒥 := Classical.decEq _

/-- The literal basis of the fixed original integer coordinate
lattice, with the book active columns first and the book free
columns second. No independently chosen complementary lattice. -/
def actualBookPivotActiveFreeStockBasis : Basis 𝒥 ℤ (Fin m→ℤ) :=
  ((B.pivot.basis).reindex (splt).symm).map
    (Z0.repr.trans (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin m)))

local notation "BX" => actualBookPivotActiveFreeStockBasis Gamma normal bounds Z0 P S B

omit [FiniteDimensional ℝ D] in
theorem actualBookPivotActiveFreeStockBasis_apply (j : 𝒥) (k : Fin m) :
    BX j k=Z0.repr (normal (B.pivot.index ((splt) j)).val) k := by
  unfold actualBookPivotActiveFreeStockBasis
  rw [Basis.map_apply,Basis.reindex_apply]
  change Z0.repr (B.pivot.basis ((splt) j)) k=_
  rw [B.pivot.normal_value]

omit [FiniteDimensional ℝ D] in
/-- The actual full-group factorization coming from this prescribed
global lattice marking is exactly the book's literal signed monomial
phase map. In particular the marked factors act on the original
and canonical quotient by the SAME original ambient torus element. -/
theorem actualBookPivotActiveFreeStockPhase (l : J𝒻→Circle) (h : Jₐ→Circle) :
    actualOriginalStockRightMark BX l*actualOriginalStockLeftMark BX h=
      actualMixedIntegerMarking matX (l,h) := by
  let F := actualStockBasisTorusIso BX
  have he : actualOriginalStockRightMark BX l*actualOriginalStockLeftMark BX h=F (Sum.elim h l) := by
    change F (stockRightCirclePart l)*F (stockLeftCirclePart h)=_
    rw [mul_comm,←map_mul,stockLeft_mul_right_parts]
  rw [he]
  funext k
  change (∏ j : 𝒥,(Sum.elim h l j)^((stockBasisIntegerMatrix BX) k j))=
    ∏ j : J𝒻⊕Jₐ,(Sum.elim l h j)^(matX j k)
  have hb (j:𝒥) : stockBasisIntegerMatrix BX k j=BX j k := by
    rw [stockBasisIntegerMatrix,LinearMap.toMatrix'_apply]
    have he : (BX).equivFun (BX j)=Pi.single j (1:ℤ) := by
      funext u
      by_cases hu : u=j
      · subst u
        simp [Basis.equivFun_self]
      · rw [Pi.single_eq_of_ne hu,Basis.equivFun_self,if_neg (Ne.symm hu)]
    have hs : (BX).equivFun.symm (Pi.single j (1:ℤ))=BX j :=
      (BX).equivFun.injective
        (((BX).equivFun.apply_symm_apply _).trans he.symm)
    exact congrFun hs k
  simp only [hb]
  rw [←(Equiv.sumComm J𝒻 Jₐ).prod_comp (fun j : 𝒥↦(Sum.elim h l j)^(BX j k))]
  apply Finset.prod_congr rfl
  intro j _
  rw [actualBookPivotActiveFreeStockBasis_apply]
  cases j <;> rfl

omit [FiniteDimensional ℝ D] in
/-- Exact full original fixed-index torus coverage by the same
book-marked free and active phase variables, not just their images
at the regular free locus. -/
theorem actualBookPivotStockPhase_surjective :
    Surjective (actualMixedIntegerMarking matX : (J𝒻→Circle)×(Jₐ→Circle)→Tₛ) := by
  intro t
  let F := actualStockBasisTorusIso BX
  let z := F.symm t
  let h : Jₐ→Circle := fun i↦z (Sum.inl i)
  let l : J𝒻→Circle := fun j↦z (Sum.inr j)
  have hz : Sum.elim h l=z := by funext i;cases i <;> rfl
  refine ⟨(l,h),?_⟩
  rw [←actualBookPivotActiveFreeStockPhase]
  change F (stockRightCirclePart l)*F (stockLeftCirclePart h)=_
  rw [mul_comm,←map_mul,stockLeft_mul_right_parts,hz]
  exact F.apply_symm_apply t

end CannasHarness.Chapter29ActualCanonicalPivotStockMark
