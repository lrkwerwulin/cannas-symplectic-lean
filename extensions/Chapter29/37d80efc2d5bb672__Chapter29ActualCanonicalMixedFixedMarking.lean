import CannasHarness.Chapter29BookFixedStockAction
import CannasHarness.Chapter29ActualCanonicalMixedIntegerPhase
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology TopologicalSpace
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Chapter29ActualCanonicalMixedFixedMarking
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

omit [FiniteDimensional ℝ D] in
/-- The literal normal-column monomial, with the output in any
marked integral basis, is the true integral change-of-basis applied
to the original local pivot phases. -/
theorem actualCanonicalMixedPhase_basisMarking {l : ℕ} (T : Basis (Fin l) ℤ Gamma) (a : Gₘ) :
    actualMixedIntegerMarking
      (fun j k↦T.repr (normal (B.pivot.index ((splt) ((Equiv.sumComm K𝒻 Kₐ) j))).val) k) a =
    integralBasisCircleMap Gamma B.pivot.basis T (Phi a) := by
  classical
  let e : K𝒻⊕Kₐ≃Fin n := (Equiv.sumComm K𝒻 Kₐ).trans (splt)
  funext k
  change (∏ j : K𝒻⊕Kₐ,(Sum.elim a.1 a.2 j)^
    (T.repr (normal (B.pivot.index (e j)).val) k))=
    ∏ i : Fin n,(Phi a i)^(T.repr (B.pivot.basis i) k)
  rw [←e.prod_comp (fun i : Fin n↦(Phi a i)^(T.repr (B.pivot.basis i) k))]
  apply Finset.prod_congr rfl
  intro j _
  have hj : Phi a (e j)=Sum.elim a.1 a.2 j := by
    change Sum.elim a.2 a.1 ((splt).symm ((splt) ((Equiv.sumComm K𝒻 Kₐ) j)))=_
    rw [Equiv.symm_apply_apply]
    cases j <;> rfl
  rw [hj,B.pivot.normal_value]

/-- The same closed-wall action in the user's fixed original Z0
marking. No point-dependent change of the acting original torus. -/
def actualCanonicalMixedFixedIntegerMatrix (j : K𝒻⊕Kₐ) (k : Fin m) : ℤ :=
  Z0.repr (normal (B.pivot.index ((splt) ((Equiv.sumComm K𝒻 Kₐ) j))).val) k

local notation "matFixed" => actualCanonicalMixedFixedIntegerMatrix Gamma normal bounds Z0 P S B

include R0 h0 in
theorem actualCanonicalMixedFixedMarking_push (a : Gₘ) :
    rho (actualMixedIntegerMarking matFixed a)=
      actualCanonicalMixedResidualPhase Gamma normal bounds P S hCompact q hq hPrim hCharts B a := by
  have hP : ∀i,(PivR) i=(B.pivot.basis i).val :=
    actualPeriodBasisRealExtension_value Gamma Z0 R0 h0 B.pivot.basis
  have hG : ∀i,RR i=((BZ) i).val :=
    actualPeriodBasisRealExtension_value Gamma Z0 R0 h0 BZ
  have hR : ∀i,R0 i=(Z0 i).val := fun i↦(h0 i).symm
  have h₀ : actualMixedIntegerMarking matFixed a=integralBasisCircleMap Gamma B.pivot.basis Z0 (Phi a) :=
    actualCanonicalMixedPhase_basisMarking Gamma normal bounds P S B Z0 a
  have h₁ : actualMixedIntegerMarking
      (actualCanonicalMixedResidualIntegerMatrix Gamma normal bounds P S hCompact q hq hPrim hCharts B) a=
        integralBasisCircleMap Gamma B.pivot.basis BZ (Phi a) :=
    actualCanonicalMixedPhase_basisMarking Gamma normal bounds P S B BZ a
  rw [actualCanonicalMixedResidualIntegerMatrix_marking, h₀, h₁]
  obtain ⟨v,hv⟩ := basedNativeCircleExp_surjective (PivR) 1 one_ne_zero (Phi a)
  rw [←hv,integralBasisCircleMap_exp Gamma B.pivot.basis Z0 (PivR) R0 hP hR,
    integralBasisCircleMap_exp Gamma Z0 BZ R0 RR hR hG,
    integralBasisCircleMap_exp Gamma B.pivot.basis BZ (PivR) RR hP hG]

/-- Actual original marked smooth action as a native MulAction on
the same quotient, not a transported replacement of the quotient. -/
@[implicit_reducible]
def actualBookCanonicalFixedMulAction : MulAction (Fin m→Circle) Q0 := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  letI := standardCircleProductChartedSpace (Fin m)
  exact { smul := (psi).action, one_smul := (psi).one, mul_smul := (psi).mul }

local notation "actFixed" => actualBookCanonicalFixedMulAction Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts

theorem actualCanonicalMixedChart_fixed_equivariant (a : Gₘ) (p : UMₘ) :
    letI := CSQ
    letI := actFixed
    let pa : UMₘ := ⟨stockMixedAct a p.val,
      actualCanonicalMixedModelOpen_invariant Gamma normal bounds Z0 R0 h0 P S B a p⟩
    (Eₘ pa).val=actualMixedIntegerMarking matFixed a•(Eₘ p).val := by
  letI := CSQ
  letI := actFixed
  let pa : UMₘ := ⟨stockMixedAct a p.val,
      actualCanonicalMixedModelOpen_invariant Gamma normal bounds Z0 R0 h0 P S B a p⟩
  change (Eₘ pa).val=resAct (rho (actualMixedIntegerMarking matFixed a)) (Eₘ p).val
  rw [actualCanonicalMixedFixedMarking_push Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B a]
  exact actualCanonicalMixedChart_equivariant Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts B a p

theorem actualBookCanonicalFixed_moment_invariant (t : Fin m→Circle) (y : Q0) :
    letI := actFixed
    muQ (t•y)=muQ y :=
  actualOriginalResidualMoment_fullAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    (actualResidualTorusSection Gamma normal bounds P S hCompact q hq hPrim hCharts (rho t)) y

end CannasHarness.Chapter29ActualCanonicalMixedFixedMarking
