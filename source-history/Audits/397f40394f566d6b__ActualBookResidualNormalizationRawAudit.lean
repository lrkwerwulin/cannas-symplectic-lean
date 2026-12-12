import CannasHarness.Chapter29BookResidualNormalization

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace ActualBookResidualNormalizationRawAudit
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch25InvariantWedge
open CannasHarness.Smooth.Ch25BasicDescent
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29KernelHamiltonianTensor
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalKernelCompactFreeAction
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalZeroNativeTangents
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalZeroNativeSubmersion
open CannasHarness.Chapter29OriginalQuotientCharacteristic
open CannasHarness.Chapter29ActiveRealNormalKernel
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29ActiveCoordinateTorusIntersection
open CannasHarness.Chapter29OriginalKernelLieCalibration
open CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
open CannasHarness.Chapter29OriginalComplexStandardForm
open CannasHarness.Chapter29ConstantNativeFormPullback
open CannasHarness.Chapter29OriginalLevelBasicForm
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter29OriginalResidualTorusAction
open CannasHarness.Chapter29OriginalResidualSymplecticAction
open CannasHarness.Chapter29OriginalKernelPivotData

open CannasHarness.Chapter29ResidualDiagonalHamiltonian
open CannasHarness.Chapter29OriginalFullTorusQuotientAction
open CannasHarness.Chapter29PredicateLevelNativeMaps
open CannasHarness.Chapter29KernelZeroNativeTangentData
attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace
open CannasHarness.Chapter29ResidualNativeOrbitVelocity
open CannasHarness.Chapter29OriginalReducedSymplecticForm
open CannasHarness.Chapter29OriginalResidualHamiltonian
open CannasHarness.Chapter29ResidualNativeLieEquiv
open CannasHarness.Chapter29OriginalResidualMomentMap
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))
local notation "N0" => OriginalNativeKernel Gamma normal Z0 S.indices
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "HN" => CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts)
local notation "HZ" => ActualKernelLevelModel Gamma normal S.indices
local notation "HQ" => EuclideanSpace ℝ (Fin (Module.finrank ℝ HZ-Module.finrank ℝ HN))
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "psi" => actualOriginalKernelZeroSmoothAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "hfree" => actualOriginalKernelZeroSmoothAction_free Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "pi0" => actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S
local notation "CSQ" => actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts






local notation "TR" => Fin n→Circle
local notation "HR" => CircleProductModel (Fin n)
local notation "muQ" => actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "genR" => actualResidualNativeGenerator Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "eR" => actualResidualLieEquiv Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "psiR" => actualResidualTorusSmoothAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "omegaQ" => actualOriginalReducedSymplecticForm Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts


local notation "B1" => actualResidualRealBasis Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "G0" => actualOriginalNormalPivotData Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "expR" => actualResidualParameterExp Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts


open CannasHarness.Chapter29BookUnitPeriod
open CannasHarness.Chapter29NonzeroSymplecticScale
local notation "genB" => actualBookResidualNativeGenerator Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "muN" => actualResidualNativeMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "dualR" => actualResidualDualTransport Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "cB" => (2*Real.pi)
local notation "aB" => (2*Real.pi)⁻¹


open CannasHarness.Chapter29BookResidualNormalization
local notation "expB" => actualBookResidualParameterExp Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "omegaB" => actualBookReducedSymplecticForm Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "muB" => actualBookResidualNativeMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

example (v : D) (t : ℝ) (k : Fin n) : expB v t k=Circle.exp (2*Real.pi*t*((B1).coord k v)) :=
  actualBookResidualParameterExp_value Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v t k
example (v : D) : expB v 0=1 := actualBookResidualParameterExp_zero Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v
example (v : D) : letI := standardCircleProductChartedSpace (Fin n);
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,HR) ∞ (expB v) := actualBookResidualParameterExp_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v
example (v : D) : letI := standardCircleProductChartedSpace (Fin n);genB v=(2*Real.pi)•genR v :=
  actualBookResidualNativeGenerator_scale Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v
example (v : D) : letI := standardCircleProductChartedSpace (Fin n);
    genB v=mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,HR) (expB v) 0 (1 : ℝ) := rfl
example (v : D) : letI := standardCircleProductChartedSpace (Fin n);
    HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,HR) (expB v) 0 (ContinuousLinearMap.toSpanSingleton ℝ (genB v)) :=
  actualBookResidualParameterExp_hasMFDerivAt Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v
example (k : Fin n) : expB ((B1) k) 1=1 := actualBookResidualParameterExp_basis_one Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts k
example (v : D) : expB v 1=1↔∀k : Fin n,∃z : ℤ,(B1).coord k v=(z : ℝ) :=
  actualBookResidualParameterExp_one_iff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v
example (k : Fin n) (t : ℝ) : expB ((B1) k) t=1↔∃z : ℤ,t=(z : ℝ) :=
  actualBookResidualParameterExp_basis_exact Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts k t
example : letI := CSN;letI := (B0).chartedSpace;letI := CSQ;
    letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts;
    (omegaB).form=aB•(omegaQ).form := actualBookReducedSymplecticForm_scale Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : letI := CSN;letI := (B0).chartedSpace;letI := CSQ;
    letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts;
    Form.IsSmooth (omegaB).form∧Form.IsClosed (omegaB).form∧Form.IsNondegenerate (omegaB).form := by
  letI := CSN;letI := (B0).chartedSpace;letI := CSQ
  letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  exact (omegaB).isSymplectic
example (b : Q0) (v : D) : letI := standardCircleProductChartedSpace (Fin n);muB b (genB v)=muQ b v :=
  actualBookResidualNativeMoment_calibration Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts b v
example : letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ;
    letI := standardCircleProductLieGroup (Fin n);
    letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts;
    IsMomentMap psiR omegaB muB := actualBookResidualNativeMoment_isMomentMap Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ;
    letI := standardCircleProductLieGroup (Fin n);
    letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts;
    (psiR).IsHamiltonian omegaB := actualBookResidualAction_isHamiltonian Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example (v : D) (b : Q0) (u : HQ) : letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ;
    letI := standardCircleProductLieGroup (Fin n);
    letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts;
    mfderiv 𝓘(ℝ,HQ) 𝓘(ℝ,ℝ) (fun x : Q0↦muQ x v) b u=Form.eval₂ (omegaB).form b ((psiR).fundamental (genB v) b) u :=
  actualBookResidualHamiltonian_equation Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v b u
example (v : D) : letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ;
    letI := standardCircleProductLieGroup (Fin n);
    letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts;
    (psiR).IsHamiltonianWithGenerator omegaB (genB v) := actualBookResidualHamiltonian_withGenerator Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v
example : letI := CSN;letI := (B0).chartedSpace;letI := CSQ;
    letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts;
    Form.pullback (E := HZ) pi0 (omegaB).form=aB•Form.pullback (E := HZ) (Subtype.val : Z→S.indices→ℂ) (actualComplexStandardForm S.indices) :=
  actualBookReducedSymplecticForm_pullback Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : letI := standardCircleProductChartedSpace (Fin n);
    Set.range muB=(fun xi : D→L[ℝ]ℝ↦aB•dualR xi) '' P := actualBookResidualNativeMoment_image Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : Set.range muQ=P := actualOriginalResidualMoment_image Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] (w : SymplecticForm E M) :
    Form.IsSymplectic (nonzeroSymplecticScale (-1) (by norm_num) w).form := (nonzeroSymplecticScale (-1) (by norm_num) w).isSymplectic

end ActualBookResidualNormalizationRawAudit

#print axioms CannasHarness.Chapter29BookResidualNormalization.actualBookReducedSymplecticForm
#print axioms CannasHarness.Chapter29BookResidualNormalization.actualBookReducedSymplecticForm_scale
#print axioms CannasHarness.Chapter29BookResidualNormalization.actualBookResidualNativeMoment
#print axioms CannasHarness.Chapter29BookResidualNormalization.actualBookResidualNativeMoment_calibration
#print axioms CannasHarness.Chapter29BookResidualNormalization.actualBookResidualNativeMoment_isMomentMap
#print axioms CannasHarness.Chapter29BookResidualNormalization.actualBookResidualAction_isHamiltonian
#print axioms CannasHarness.Chapter29BookResidualNormalization.actualBookResidualHamiltonian_equation
#print axioms CannasHarness.Chapter29BookResidualNormalization.actualBookResidualHamiltonian_withGenerator
#print axioms CannasHarness.Chapter29BookResidualNormalization.actualBookReducedSymplecticForm_pullback
#print axioms CannasHarness.Chapter29BookResidualNormalization.actualBookResidualNativeMoment_image
#print axioms CannasHarness.Chapter29BookUnitPeriod.actualBookResidualParameterExp
#print axioms CannasHarness.Chapter29BookUnitPeriod.actualBookResidualParameterExp_value
#print axioms CannasHarness.Chapter29BookUnitPeriod.actualBookResidualParameterExp_zero
#print axioms CannasHarness.Chapter29BookUnitPeriod.actualBookResidualParameterExp_contMDiff
#print axioms CannasHarness.Chapter29BookUnitPeriod.actualBookResidualNativeGenerator
#print axioms CannasHarness.Chapter29BookUnitPeriod.actualBookResidualNativeGenerator_scale
#print axioms CannasHarness.Chapter29BookUnitPeriod.actualBookResidualParameterExp_hasMFDerivAt
#print axioms CannasHarness.Chapter29BookUnitPeriod.actualBookResidualParameterExp_basis_one
#print axioms CannasHarness.Chapter29BookUnitPeriod.actualBookResidualParameterExp_one_iff
#print axioms CannasHarness.Chapter29BookUnitPeriod.actualBookResidualParameterExp_basis_exact
#print axioms CannasHarness.Chapter29NonzeroSymplecticScale.nonzeroSymplecticScale
#print axioms CannasHarness.Chapter29NonzeroSymplecticScale.nonzeroSymplecticScale_form
#print axioms CannasHarness.Chapter29NonzeroSymplecticScale.nonzeroSymplecticScale_eval
#print axioms CannasHarness.Chapter29NonzeroSymplecticScale.actualSymplecticAction_nonzeroScale
#print axioms CannasHarness.Chapter29NonzeroSymplecticScale.actualMomentMap_nonzeroScale
#print axioms CannasHarness.Chapter29NonzeroSymplecticScale.actualHamiltonianAction_nonzeroScale
