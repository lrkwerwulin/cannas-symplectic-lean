import CannasHarness.Chapter29OriginalStrictMomentPoint
import Mathlib.Algebra.Group.Action.Faithful

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29OriginalResidualEffective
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

/-- A specific ACTUAL original quotient point over the genuinely
constructed strictly feasible covector, not an assumed free orbit. -/
def actualOriginalNonzeroQuotientPoint : Q0 := pi0 z0
local notation "b0" => actualOriginalNonzeroQuotientPoint Gamma normal bounds Z0 P S hCompact q hq hCharts

/-- The actual residual orbit map at this constructed original point
is INJECTIVE. Equality of quotient points is converted to an actual
full-N representative; all nonzero ambient coordinates then cancel. -/
theorem actualResidualNonzeroPoint_orbit_map_injective :
    Function.Injective (fun t : TR↦resAct t b0) := by
  intro g h hEq
  change pi0 (actualKernelZeroRotation Gamma normal bounds S.indices (secT g) z0)=
    pi0 (actualKernelZeroRotation Gamma normal bounds S.indices (secT h) z0) at hEq
  obtain ⟨a,ha⟩ := Quotient.exact hEq
  change actualKernelZeroRotation Gamma normal bounds S.indices a.val
    (actualKernelZeroRotation Gamma normal bounds S.indices (secT h) z0)=
    actualKernelZeroRotation Gamma normal bounds S.indices (secT g) z0 at ha
  rw [←actualKernelZeroRotation_mul] at ha
  have hPhase : a.val*secT h=secT g := by
    funext i
    apply Circle.coe_injective
    have hi := congrArg (fun z : Z↦z.val i) ha
    change (((a.val*secT h) i : Circle) : ℂ)*(z0).val i=(secT g i : ℂ)*(z0).val i at hi
    exact mul_right_cancel₀
      (actualOriginalNonzeroLevelPoint_nonzero Gamma normal bounds P S hCompact q hq hCharts i) hi
  have haK : a.val∈(prT).ker := by
    rw [actualResidualTorusProjection_kernel Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts]
    exact a.property
  have haT : prT a.val=1 := haK
  have hh := congrArg prT hPhase
  rw [map_mul,haT,actualResidualTorusProjection_section,actualResidualTorusProjection_section,one_mul] at hh
  exact hh.symm

/-- True EFFECTIVENESS on the WHOLE original quotient. Only one
constructed free residual point is used; boundary stabilizers are not
incorrectly asserted trivial everywhere. -/
theorem actualResidualTorusAction_effective (t : TR)
    (ht : ∀b : Q0,resAct t b=b) : t=1 := by
  apply actualResidualNonzeroPoint_orbit_map_injective Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
  have hOne : resAct 1 b0=b0 := by
    change actualFullTorusQuotientAction Gamma normal bounds Z0 P S (secT 1) b0=b0
    rw [map_one]
    exact actualFullTorusQuotientAction_one Gamma normal bounds Z0 P S b0
  exact (ht b0).trans hOne.symm

/-- Equivalent actual injectivity of the group-to-transformation map. -/
theorem actualResidualTorusAction_injective : Function.Injective (fun t : TR↦resAct t) := by
  intro g h heq
  exact actualResidualNonzeroPoint_orbit_map_injective Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
    (congrFun heq b0)

/-- The ACTUAL native residual SmoothAction has a genuine trivial
stabilizer at the constructed point, not a supplied free-point witness. -/
theorem actualResidualNonzeroPoint_stabilizer :
    letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ;
    (psiR).stabilizer b0=⊥ := by
  letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ
  ext t
  change resAct t b0=b0↔t=1
  constructor
  · intro ht
    apply actualResidualNonzeroPoint_orbit_map_injective Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
    exact ht.trans ((psiR).one b0).symm
  · rintro rfl
    exact (psiR).one b0

/-- Canonical Mathlib FaithfulSMul for the SAME actual native residual
action, on the SAME original quotient atlas. -/
theorem actualResidualTorusFaithfulSMul :
    letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ;
    letI := standardCircleProductLieGroup (Fin n)
    letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    letI : MulAction TR Q0 := (psiR).toMulAction
    FaithfulSMul TR Q0 := by
  letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ
  letI := standardCircleProductLieGroup (Fin n)
  letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  letI : MulAction TR Q0 := (psiR).toMulAction
  constructor
  intro g h heq
  exact actualResidualNonzeroPoint_orbit_map_injective Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts (heq b0)

end CannasHarness.Chapter29OriginalResidualEffective
