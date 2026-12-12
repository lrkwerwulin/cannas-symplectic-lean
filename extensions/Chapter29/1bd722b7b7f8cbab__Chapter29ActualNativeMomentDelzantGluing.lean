import CannasHarness.Chapter29ActualCanonicalBookGlobalFromOrbitGerms
import CannasHarness.Chapter29ActualBookNativeCoordinateRead
import CannasHarness.Chapter28ActualMarkedEndpointOrbitGerm
import CannasHarness.Chapter27ActualNativeTorusConvexityAB
import CannasHarness.Chapter28ActualOriginalHamiltonianMarkingData
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology TopologicalSpace Function
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Chapter29ActualNativeMomentDelzantGluing
open CannasHarness.Smooth
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalZeroNativeSubmersion
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalResidualTorusAction
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter29OriginalResidualOrbitMoment
open CannasHarness.Chapter29ActualBookMarkedDualCoordinates
open CannasHarness.Chapter29BookFixedStockAction
open CannasHarness.Chapter29BookResidualNormalization
open CannasHarness.Chapter29ActualCanonicalBookGlueAction
open CannasHarness.Chapter29ActualBookMarkedInterior
open CannasHarness.Chapter29ActualCanonicalMixedFixedMarking
open CannasHarness.Chapter29ActualCanonicalBookGlobalFromLocal
open CannasHarness.Chapter28NativeSaturatedMomentComparison
open CannasHarness.Chapter28ActualFiniteNativeMomentComparisonCover
open CannasHarness.Chapter29ActualCanonicalBookGlobalFromOrbitGerms
open CannasHarness.Chapter29ActualBookNativeCoordinateRead
open CannasHarness.Chapter28ActualMarkedEndpointOrbitGerm
open CannasHarness.Smooth.Ch27HigherRank
open CannasHarness.Chapter28ActualOriginalHamiltonianMarkingData
open CannasHarness.Chapter29StandardCircleProductManifold
variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma P p))
local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "HN" => CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts)
local notation "HZ" => ActualKernelLevelModel Gamma normal S.indices
local notation "HQ" => EuclideanSpace ℝ (Fin (Module.finrank ℝ HZ-Module.finrank ℝ HN))
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "CSQ" => actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "IMQ" => actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "muQ" => actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "muP" => actualOriginalResidualMomentToCarrier Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "phaseQ" => actualOriginalResidualPhaseMap Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
local notation "Tdual" => actualBookMarkedDualCoordinates R0
local notation "νBook" => ((Tdual : (D→L[ℝ]ℝ)→(Fin m→ℝ)) ∘ muQ)
local notation "Iᴺ" => 𝓘(ℝ,HQ)
local notation "Vₛ" => (Fin m→ℝ)
local notation "Tₛ" => (Fin m→Circle)
local notation "Poly" => ((Tdual) '' P)
local notation "actFixed" => actualBookCanonicalFixedMulAction Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts
local notation "OmegaBook" => actualBookReducedSymplecticForm Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts


local notation "DS" => CircleProductModel (Fin m)
local notation "πStock" => actualBookNativeCoordinateRead m
local notation "muStock" => actualBookFixedStockMoment Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts
local notation "qAct" => actualBookFixedStockAction Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts
local instance stockOriginalCharts : ChartedSpace DS Tₛ := standardCircleProductChartedSpace (Fin m)
local instance stockOriginalLie : LieGroup 𝓘(ℝ,DS) ∞ Tₛ := standardCircleProductLieGroup (Fin m)

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M]
local notation "Iᴹ" => 𝓘(ℝ,E)
variable (φ : SmoothAction (CircleProductModel (Fin m)) (Fin m→Circle) E M)
  (Ω : SymplecticForm E M) (μ : M→(CircleProductModel (Fin m))→L[ℝ]ℝ)
  (hμ : IsMomentMap φ Ω μ)

include hμ in
/-- The verified all-rank original 27.1 connected-fiber theorem
gives the exact fibers in the common FIXED stock moment coordinates
used by the Delzant overlap/gluing pipeline. -/
theorem actualNativeMarkedMomentFiber_preconnected (v : Vₛ) :
    IsPreconnected ((πStock ∘ μ) ⁻¹' ({v}:Set Vₛ)) := by
  have h : (πStock ∘ μ) ⁻¹' ({v}:Set Vₛ)=μ ⁻¹' ({(πStock).symm v}:Set (DS→L[ℝ]ℝ)) := by
    ext x
    simp only [mem_preimage,Function.comp_apply,mem_singleton_iff]
    exact ⟨fun e↦((πStock).symm_apply_apply (μ x)).symm.trans (congrArg (πStock).symm e),
      fun e↦(congrArg (πStock) e).trans ((πStock).apply_symm_apply v)⟩
  rw [h]
  exact (actual_original_native_torus_A_and_B (Fin m) φ Ω μ hμ).1 ((πStock).symm v)

include hμ in
/-- Global native marked coordinate and full native Hamiltonian
moment comparison after actual local orbit germs have been built.
The original all-ranks connectedness and original invariance are
derived, not additional geometric assumptions. This theorem
does not itself construct the still separate original orbit charts. -/
theorem exists_actualNativeDelzantGlobal_of_original_orbitGerms
    (hImage : range (πStock ∘ μ)=Poly)
    (hLocal : letI := CSN
      letI := (B0).chartedSpace
      letI := CSQ
      letI := IMQ
      letI := actualNativeMomentComparisonMulAction φ
      letI := actFixed
      ∀v∈Poly,Nonempty (ActualLocalMomentOrbitGerm (G:=Tₛ) (πStock ∘ μ) νBook Ω.form (OmegaBook).form v)) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    letI := IMQ
    ∃ e : Diffeomorph Iᴹ Iᴺ M Q0 ∞,
      (∀x,muStock (e x)=μ x) ∧ (∀(a : Tₛ)(x : M),e (φ.action a x)=(qAct).action a (e x)) ∧
      IsSymplectomorphism Ω OmegaBook e := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  letI := IMQ
  letI := actualNativeMomentComparisonMulAction φ
  letI := actFixed
  letI : ContinuousSMul Tₛ M := ⟨φ.smooth.continuous⟩
  have hS : ContMDiff Iᴹ 𝓘(ℝ,Vₛ) ∞ (πStock ∘ μ) :=
    ((πStock).toContinuousLinearMap.contDiff.contMDiff).comp hμ.smooth
  have hInv (g:Tₛ)(p:M) : (πStock ∘ μ) (g•p)=(πStock ∘ μ) p :=
    congrArg (πStock) (actualOriginalMoment_isInvariant φ Ω μ hμ g p)
  obtain ⟨e,he,hEq,hForm⟩ := exists_actualCanonicalBookGlobalComparison_of_orbitGerms
    Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts Ω
    (πStock ∘ μ) hS hImage hInv
    (fun v _hv↦actualNativeMarkedMomentFiber_preconnected φ Ω μ hμ v) hLocal
  refine ⟨e,?_ ,hEq,hForm⟩
  intro x
  apply (πStock).injective
  exact (actualBookNativeCoordinateRead_moment Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts (e x)).trans (he x)

end CannasHarness.Chapter29ActualNativeMomentDelzantGluing
