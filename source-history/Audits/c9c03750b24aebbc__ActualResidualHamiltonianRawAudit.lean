import CannasHarness.Chapter29OriginalResidualMomentMap

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace ActualResidualHamiltonianRawAudit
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
open CannasHarness.Chapter29OriginalResidualMomentMap
attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace
open CannasHarness.Chapter29ResidualNativeOrbitVelocity
open CannasHarness.Chapter29OriginalReducedSymplecticForm
open CannasHarness.Chapter29OriginalResidualHamiltonian
open CannasHarness.Chapter29ResidualNativeLieEquiv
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

local notation "liftR" => actualResidualRealLift Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "muA" => actualResidualAmbientMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "curveZ" => actualResidualLevelOrbitCurve Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "velZ" => actualResidualLevelVelocity Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "velQ" => actualResidualQuotientVelocity Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "expR" => actualResidualParameterExp Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "ExpD" => actualResidualExponential Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "L0" => actualResidualLieDifferential Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "muN" => actualResidualNativeMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "dualR" => actualResidualDualTransport Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

example (z : S.indices→ℂ) (a : S.indices→ℝ) :
    actualKernelMomentDifferential Gamma normal S.indices z (actualDiagonalVelocity S.indices z a)=0 :=
  actualDiagonalVelocity_tangent Gamma normal S.indices z a
example (z : S.indices→ℂ) (a : S.indices→ℝ) :
    HasFDerivAt (fun w : S.indices→ℂ↦∑i,a i*(bounds i.val-Complex.normSq (w i)/2))
      (actualComplexStandardOmega S.indices (actualDiagonalVelocity S.indices z a)) z :=
  actualDiagonalComponent_hasFDerivAt bounds S.indices z a
example (v : D) : actualOriginalRealNormalMap Gamma normal S.indices (liftR v)=v :=
  actualResidualRealLift_rightInverse Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v
example (z : S.indices→ℂ) (v : D) : HasFDerivAt (fun w : S.indices→ℂ↦muA w v)
    (actualComplexStandardOmega S.indices (actualDiagonalVelocity S.indices z (liftR v))) z :=
  actualResidualMoment_component_hasFDerivAt Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z v
example (v : D) : expR v 0=1 := actualResidualParameterExp_zero Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v
example (v : D) (z : Z) : curveZ v z 0=z := actualResidualLevelOrbitCurve_zero Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v z
example (v : D) (z : Z) : letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,HZ) ∞ (curveZ v z) :=
  actualResidualLevelOrbitCurve_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v z
example (v : D) (z : Z) : letI := (B0).chartedSpace;
    HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,HZ) (curveZ v z) 0 (ContinuousLinearMap.toSpanSingleton ℝ (velZ v z)) :=
  actualResidualLevelOrbitCurve_hasMFDerivAt Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v z
example (v : D) (z : Z) : letI := (B0).chartedSpace;
    mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,S.indices→ℂ) (Subtype.val : Z→S.indices→ℂ) z (velZ v z)=
      actualDiagonalVelocity S.indices z.val (liftR v) :=
  actualResidualLevelVelocity_inclusion Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v z
example (v : D) (z : Z) : letI := CSN;letI := (B0).chartedSpace;letI := CSQ;
    velQ v (pi0 z)=mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z (velZ v z) :=
  actualResidualQuotientVelocity_projection Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v z
example (v : D) (b : Q0) : letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ;
    letI := standardCircleProductLieGroup (Fin n);letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts;
    (psiR).fundamental (genR v) b=velQ v b :=
  actualResidualNativeGenerator_fundamental Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v b
example (v : D) (b : Q0) (u : HQ) : letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ;
    letI := standardCircleProductLieGroup (Fin n);letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts;
    mfderiv 𝓘(ℝ,HQ) 𝓘(ℝ,ℝ) (fun x : Q0↦muQ x v) b u=Form.eval₂ (omegaQ).form b ((psiR).fundamental (genR v) b) u :=
  actualResidualHamiltonian_native_equation Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v b u
example (v : D) : letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ;
    letI := standardCircleProductLieGroup (Fin n);letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts;
    (psiR).IsHamiltonianWithGenerator omegaQ (genR v) := actualResidualHamiltonian_withGenerator Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v
example : letI := standardCircleProductChartedSpace (Fin n);ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,HR) ∞ ExpD :=
  actualResidualExponential_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : letI := standardCircleProductChartedSpace (Fin n);Function.Injective L0 :=
  actualResidualLieDifferential_injective Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : letI := standardCircleProductChartedSpace (Fin n);Nonempty (D≃L[ℝ]TangentSpace 𝓘(ℝ,HR) (1 : TR)) := ⟨eR⟩
example (v : D) : letI := standardCircleProductChartedSpace (Fin n);genR v=eR v :=
  actualResidualLieEquiv_generator Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v
example (b : Q0) (v : D) : letI := standardCircleProductChartedSpace (Fin n);muN b (eR v)=muQ b v :=
  actualResidualNativeMoment_calibration Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts b v
example (b : Q0) (v : D) : letI := standardCircleProductChartedSpace (Fin n);muN b (genR v)=muQ b v :=
  actualResidualNativeMoment_generator Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts b v
example : letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ;
    ContMDiff 𝓘(ℝ,HQ) 𝓘(ℝ,HR→L[ℝ]ℝ) ∞ muN :=
  actualResidualNativeMoment_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ;
    letI := standardCircleProductLieGroup (Fin n);letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts;
    IsMomentMap psiR omegaQ muN := actualResidualNativeMoment_isMomentMap Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ;
    letI := standardCircleProductLieGroup (Fin n);letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts;
    (psiR).IsHamiltonian omegaQ := actualResidualNativeAction_isHamiltonian Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : Set.range muQ=P := actualOriginalResidualMoment_image Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : letI := standardCircleProductChartedSpace (Fin n);Set.range muN=dualR '' P :=
  actualResidualNativeMoment_image Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

end ActualResidualHamiltonianRawAudit

#print axioms CannasHarness.Chapter29OriginalResidualHamiltonian.actualResidualHamiltonian_component_smooth
#print axioms CannasHarness.Chapter29OriginalResidualHamiltonian.actualResidualHamiltonian_source_derivative
#print axioms CannasHarness.Chapter29OriginalResidualHamiltonian.actualResidualHamiltonian_native_equation
#print axioms CannasHarness.Chapter29OriginalResidualHamiltonian.actualResidualHamiltonian_withGenerator
#print axioms CannasHarness.Chapter29OriginalResidualMomentMap.actualResidualDualTransport
#print axioms CannasHarness.Chapter29OriginalResidualMomentMap.actualResidualNativeMoment
#print axioms CannasHarness.Chapter29OriginalResidualMomentMap.actualResidualNativeMoment_calibration
#print axioms CannasHarness.Chapter29OriginalResidualMomentMap.actualResidualNativeMoment_generator
#print axioms CannasHarness.Chapter29OriginalResidualMomentMap.actualResidualNativeMoment_image
#print axioms CannasHarness.Chapter29OriginalResidualMomentMap.actualResidualNativeMoment_contMDiff
#print axioms CannasHarness.Chapter29OriginalResidualMomentMap.actualResidualNativeAdjoint
#print axioms CannasHarness.Chapter29OriginalResidualMomentMap.actualResidualNativeMoment_isMomentMap
#print axioms CannasHarness.Chapter29OriginalResidualMomentMap.actualResidualNativeAction_isHamiltonian
#print axioms CannasHarness.Chapter29ResidualDiagonalHamiltonian.actualDiagonalVelocity
#print axioms CannasHarness.Chapter29ResidualDiagonalHamiltonian.actualDiagonalVelocity_tangent
#print axioms CannasHarness.Chapter29ResidualDiagonalHamiltonian.actualDiagonalComponent_hasFDerivAt
#print axioms CannasHarness.Chapter29ResidualDiagonalHamiltonian.actualResidualRealLift
#print axioms CannasHarness.Chapter29ResidualDiagonalHamiltonian.actualResidualRealLift_pivot
#print axioms CannasHarness.Chapter29ResidualDiagonalHamiltonian.actualResidualRealLift_free
#print axioms CannasHarness.Chapter29ResidualDiagonalHamiltonian.actualResidualRealLift_rightInverse
#print axioms CannasHarness.Chapter29ResidualDiagonalHamiltonian.actualResidualRealLift_exp
#print axioms CannasHarness.Chapter29ResidualDiagonalHamiltonian.actualResidualMoment_component_phase
#print axioms CannasHarness.Chapter29ResidualDiagonalHamiltonian.actualResidualMoment_component_hasFDerivAt
#print axioms CannasHarness.Chapter29ResidualNativeLieEquiv.actualResidualExponential
#print axioms CannasHarness.Chapter29ResidualNativeLieEquiv.actualResidualExponential_zero
#print axioms CannasHarness.Chapter29ResidualNativeLieEquiv.actualResidualExponential_contMDiff
#print axioms CannasHarness.Chapter29ResidualNativeLieEquiv.actualResidualLieDifferential
#print axioms CannasHarness.Chapter29ResidualNativeLieEquiv.actualResidualLieDifferential_generator
#print axioms CannasHarness.Chapter29ResidualNativeLieEquiv.actualResidualNativeGenerator_complex
#print axioms CannasHarness.Chapter29ResidualNativeLieEquiv.actualResidualLieDifferential_injective
#print axioms CannasHarness.Chapter29ResidualNativeLieEquiv.actualResidualLieEquiv
#print axioms CannasHarness.Chapter29ResidualNativeLieEquiv.actualResidualLieEquiv_generator
#print axioms CannasHarness.Chapter29ResidualNativeOrbitVelocity.actualResidualParameterExp
#print axioms CannasHarness.Chapter29ResidualNativeOrbitVelocity.actualResidualParameterExp_zero
#print axioms CannasHarness.Chapter29ResidualNativeOrbitVelocity.actualResidualParameterExp_contMDiff
#print axioms CannasHarness.Chapter29ResidualNativeOrbitVelocity.actualResidualParameterExp_section
#print axioms CannasHarness.Chapter29ResidualNativeOrbitVelocity.actualResidualLevelOrbitCurve
#print axioms CannasHarness.Chapter29ResidualNativeOrbitVelocity.actualResidualLevelOrbitCurve_zero
#print axioms CannasHarness.Chapter29ResidualNativeOrbitVelocity.actualResidualLevelOrbitCurve_contMDiff
#print axioms CannasHarness.Chapter29ResidualNativeOrbitVelocity.actualResidualLevelOrbitCurve_ambient
#print axioms CannasHarness.Chapter29ResidualNativeOrbitVelocity.actualResidualLevelOrbitCurve_ambient_hasDerivAt
#print axioms CannasHarness.Chapter29ResidualNativeOrbitVelocity.actualResidualLevelVelocity
#print axioms CannasHarness.Chapter29ResidualNativeOrbitVelocity.actualResidualLevelVelocity_inclusion
#print axioms CannasHarness.Chapter29ResidualNativeOrbitVelocity.actualResidualLevelOrbitCurve_hasMFDerivAt
#print axioms CannasHarness.Chapter29ResidualNativeOrbitVelocity.actualResidualQuotientOrbitCurve
#print axioms CannasHarness.Chapter29ResidualNativeOrbitVelocity.actualResidualQuotientVelocity
#print axioms CannasHarness.Chapter29ResidualNativeOrbitVelocity.actualResidualQuotientVelocity_projection
#print axioms CannasHarness.Chapter29ResidualNativeOrbitVelocity.actualResidualNativeGenerator
#print axioms CannasHarness.Chapter29ResidualNativeOrbitVelocity.actualResidualNativeGenerator_fundamental
