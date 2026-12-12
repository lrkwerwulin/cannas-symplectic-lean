import CannasHarness.Chapter29OriginalResidualEffective

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace ActualOriginalToricTopologyRawAudit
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
open CannasHarness.Chapter29OriginalFullTorusQuotientAction
open CannasHarness.Chapter29OriginalResidualTorusAction
open CannasHarness.Chapter29OriginalLevelPathConnected
open CannasHarness.Chapter29OriginalStrictMomentPoint
open CannasHarness.Chapter29OriginalResidualEffective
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




local notation "TD" => S.indices→Circle
local notation "TR" => Fin n→Circle
local notation "HR" => CircleProductModel (Fin n)
local notation "z0" => actualOriginalNonzeroLevelPoint Gamma normal bounds P S hCompact q hq hCharts
local notation "secT" => actualResidualTorusSection Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "prT" => actualResidualTorusProjection Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "resAct" => actualResidualTorusAction Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
local notation "psiR" => actualResidualTorusSmoothAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

local notation "b0" => actualOriginalNonzeroQuotientPoint Gamma normal bounds Z0 P S hCompact q hq hCharts
local notation "sqrtZ" => actualOriginalSqrtLevelSection Gamma normal bounds P S
local notation "paramZ" => actualOriginalLevelParametrization Gamma normal bounds P S
local notation "xi0" => actualOriginalStrictMomentBase Gamma normal bounds P S hCompact q hq hCharts
local notation "muA" => actualResidualAmbientMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

example : Convex ℝ P := actualOriginalSelectedCarrier_convex Gamma normal bounds P S
example : PathConnectedSpace P := actualOriginalCarrier_pathConnectedSpace Gamma normal bounds P S q hq
example (xi : P) : actualRestrictedKernelMoment Gamma normal bounds S.indices (sqrtZ xi).val=0 := (sqrtZ xi).property
example : Continuous sqrtZ := actualOriginalSqrtLevelSection_continuous Gamma normal bounds P S
example : Continuous paramZ := actualOriginalLevelParametrization_continuous Gamma normal bounds P S
example : Function.Surjective paramZ := actualOriginalLevelParametrization_surjective Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example (z : Z) : paramZ (actualOriginalCoordinatePhase S.indices z.val,
    ⟨muA z.val,actualResidualAmbientMoment_mem Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z⟩)=z :=
  actualOriginalLevel_phase_parametrization Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z
example : PathConnectedSpace Z := actualOriginalLevel_pathConnectedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : PathConnectedSpace Q0 := actualOriginalQuotient_pathConnectedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : ConnectedSpace Q0 := actualOriginalQuotient_connectedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : (interior P).Nonempty := actualOriginalCarrier_interior_nonempty Gamma normal bounds P S hCompact q hq hCharts
example : ∃xi : D→L[ℝ]ℝ,xi∈P∧∀i∈S.indices,xi (normal i).val<bounds i :=
  exists_actual_original_strict_moment_base Gamma normal bounds P S hCompact q hq hCharts
example : xi0∈P∧∀i∈S.indices,xi0 (normal i).val<bounds i := actualOriginalStrictMomentBase_spec Gamma normal bounds P S hCompact q hq hCharts
example (i : S.indices) : (z0).val i≠0 := actualOriginalNonzeroLevelPoint_nonzero Gamma normal bounds P S hCompact q hq hCharts i
example : actualRestrictedKernelMoment Gamma normal bounds S.indices (z0).val=0 := (z0).property
example : b0=pi0 z0 := rfl
example : Function.Injective (fun t : TR↦resAct t b0) := actualResidualNonzeroPoint_orbit_map_injective Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
example (t : TR) (ht : ∀b : Q0,resAct t b=b) : t=1 := actualResidualTorusAction_effective Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts t ht
example : Function.Injective (fun t : TR↦resAct t) := actualResidualTorusAction_injective Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
example : letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ;
    (psiR).stabilizer b0=⊥ := actualResidualNonzeroPoint_stabilizer Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ;
    letI := standardCircleProductLieGroup (Fin n);letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts;
    letI : MulAction TR Q0 := (psiR).toMulAction;
    FaithfulSMul TR Q0 := actualResidualTorusFaithfulSMul Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : Set V) (C : V≃L[ℝ](Fin 0→ℝ)) (p : V) (U : Set V) (hU : IsOpen U) (hp : p∈U)
    (hGerm : ∀x∈U,x∈T↔∀j : Fin 0,C (x-p) j≤0) : (interior T).Nonempty :=
  actualOrthantGerm_interior_nonempty T C p U hU hp hGerm

end ActualOriginalToricTopologyRawAudit

#print axioms CannasHarness.Chapter29OriginalLevelPathConnected.actualOriginalSelectedCarrier_convex
#print axioms CannasHarness.Chapter29OriginalLevelPathConnected.actualOriginalCarrier_pathConnectedSpace
#print axioms CannasHarness.Chapter29OriginalLevelPathConnected.actualOriginalSqrtLevelSection
#print axioms CannasHarness.Chapter29OriginalLevelPathConnected.actualOriginalSqrtLevelSection_continuous
#print axioms CannasHarness.Chapter29OriginalLevelPathConnected.actualOriginalLevelParametrization
#print axioms CannasHarness.Chapter29OriginalLevelPathConnected.actualOriginalLevelParametrization_continuous
#print axioms CannasHarness.Chapter29OriginalLevelPathConnected.actualOriginalCoordinatePhase
#print axioms CannasHarness.Chapter29OriginalLevelPathConnected.actualOriginalLevel_norm_from_moment
#print axioms CannasHarness.Chapter29OriginalLevelPathConnected.actualOriginalLevel_phase_parametrization
#print axioms CannasHarness.Chapter29OriginalLevelPathConnected.actualOriginalLevelParametrization_surjective
#print axioms CannasHarness.Chapter29OriginalLevelPathConnected.actualOriginalLevel_pathConnectedSpace
#print axioms CannasHarness.Chapter29OriginalLevelPathConnected.actualOriginalQuotient_pathConnectedSpace
#print axioms CannasHarness.Chapter29OriginalLevelPathConnected.actualOriginalQuotient_connectedSpace
#print axioms CannasHarness.Chapter29OriginalResidualEffective.actualOriginalNonzeroQuotientPoint
#print axioms CannasHarness.Chapter29OriginalResidualEffective.actualResidualNonzeroPoint_orbit_map_injective
#print axioms CannasHarness.Chapter29OriginalResidualEffective.actualResidualTorusAction_effective
#print axioms CannasHarness.Chapter29OriginalResidualEffective.actualResidualTorusAction_injective
#print axioms CannasHarness.Chapter29OriginalResidualEffective.actualResidualNonzeroPoint_stabilizer
#print axioms CannasHarness.Chapter29OriginalResidualEffective.actualResidualTorusFaithfulSMul
#print axioms CannasHarness.Chapter29OriginalStrictMomentPoint.actualOrthantGerm_interior_nonempty
#print axioms CannasHarness.Chapter29OriginalStrictMomentPoint.actualOriginalCarrier_interior_nonempty
#print axioms CannasHarness.Chapter29OriginalStrictMomentPoint.exists_actual_original_strict_moment_base
#print axioms CannasHarness.Chapter29OriginalStrictMomentPoint.actualOriginalStrictMomentBase
#print axioms CannasHarness.Chapter29OriginalStrictMomentPoint.actualOriginalStrictMomentBase_spec
#print axioms CannasHarness.Chapter29OriginalStrictMomentPoint.actualOriginalNonzeroLevelPoint
#print axioms CannasHarness.Chapter29OriginalStrictMomentPoint.actualOriginalNonzeroLevelPoint_nonzero
