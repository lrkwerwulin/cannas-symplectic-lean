import CannasHarness.Chapter29OriginalResidualTorusAction
import Mathlib.Analysis.Convex.PathConnected

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29OriginalLevelPathConnected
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
local notation "muA" => actualResidualAmbientMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

omit [FiniteDimensional ℝ D] in
include S in
/-- The ORIGINAL actual carrier is convex by its literal finite-H
presentation. No separate convexity input is added. -/
theorem actualOriginalSelectedCarrier_convex : Convex ℝ P := by
  apply (congrArg (fun T : Set (D→L[ℝ]ℝ)↦Convex ℝ T) S.carrier).mpr
  intro x hx y hy a b ha hb hab i hi
  change (a•x+b•y) (normal i).val≤bounds i
  have hx' : x (normal i).val≤bounds i := hx i hi
  have hy' : y (normal i).val≤bounds i := hy i hi
  change a*x (normal i).val+b*y (normal i).val≤bounds i
  calc
    _ ≤ a*bounds i+b*bounds i := add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
    _ = (a+b)*bounds i := by ring
    _ = bounds i := by rw [hab,one_mul]

omit [FiniteDimensional ℝ D] in
include S hq in
/-- Actual path connectedness of P in its inherited subtype topology. -/
theorem actualOriginalCarrier_pathConnectedSpace : PathConnectedSpace P :=
  isPathConnected_iff_pathConnectedSpace.mp
    ((actualOriginalSelectedCarrier_convex Gamma normal bounds P S).isPathConnected ⟨q,hq⟩)

/-- Actual global nonnegative square-root section into the ORIGINAL
level. This is continuous, not falsely asserted smooth at the boundary. -/
def actualOriginalSqrtLevelSection (xi : P) : Z :=
  ⟨actualMomentLevelPoint Gamma normal bounds S.indices xi.val,
    actualMomentLevelPoint_restricted_zero Gamma normal bounds S.indices xi.val (by
      have h := (congrArg (fun T : Set (D→L[ℝ]ℝ)↦xi.val∈T) S.carrier).mp xi.property
      exact h)⟩
local notation "sqrtZ" => actualOriginalSqrtLevelSection Gamma normal bounds P S

theorem actualOriginalSqrtLevelSection_continuous : Continuous sqrtZ := by
  have h : Continuous (fun xi : P↦actualMomentLevelPoint Gamma normal bounds S.indices xi.val) := by
    apply continuous_pi
    intro i
    have he : Continuous (fun xi : P↦xi.val (normal i.val).val) :=
      (ContinuousLinearMap.apply ℝ ℝ (normal i.val).val).continuous.comp continuous_subtype_val
    exact Complex.ofRealCLM.continuous.comp
      (Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub he)))
  exact h.subtype_mk _

/-- Full coordinate phases with the actual continuous square-root
section give an actual map into the unchanged original level. -/
def actualOriginalLevelParametrization (p : TD×P) : Z :=
  actualKernelZeroRotation Gamma normal bounds S.indices p.1 (sqrtZ p.2)
local notation "paramZ" => actualOriginalLevelParametrization Gamma normal bounds P S

theorem actualOriginalLevelParametrization_continuous : Continuous paramZ := by
  have h : Continuous (fun p : TD×P↦p.1•(sqrtZ p.2).val) := by
    apply continuous_pi
    intro i
    change Continuous (fun p : TD×P↦(p.1 i : ℂ)*(sqrtZ p.2).val i)
    exact (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp
        ((actualOriginalSqrtLevelSection_continuous Gamma normal bounds P S).comp continuous_snd)))
  exact h.subtype_mk _

/-- A set-level phase choice ONLY; continuity is not claimed for arg
or for these representative phases at zero/branch cuts. -/
def actualOriginalCoordinatePhase (s : Finset I) (z : s→ℂ) : s→Circle := fun i↦Circle.exp (Complex.arg (z i))

theorem actualOriginalLevel_norm_from_moment (z : Z) (i : S.indices) :
    Real.sqrt (2*(bounds i.val-muA z.val (normal i.val).val))=‖z.val i‖ := by
  rw [←actualResidualAmbientMoment_level_norms Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z i,
    Complex.normSq_eq_norm_sq,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]

/-- TRUE surjective-coordinate identity, valid also on ALL boundary
strata where some complex coordinates are zero. -/
theorem actualOriginalLevel_phase_parametrization (z : Z) :
    paramZ (actualOriginalCoordinatePhase S.indices z.val,
      ⟨muA z.val,actualResidualAmbientMoment_mem Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z⟩)=z := by
  apply Subtype.ext
  funext i
  change (Circle.exp (Complex.arg (z.val i)) : ℂ)*
    (Real.sqrt (2*(bounds i.val-muA z.val (normal i.val).val)) : ℂ)=z.val i
  rw [actualOriginalLevel_norm_from_moment,Circle.coe_exp,mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I (z.val i)

include h0 hCompact hq hPrim hCharts in
/-- Surjectivity is actually constructed, not assumed from a polar
coordinate parametrization or from connected moment fibers. -/
theorem actualOriginalLevelParametrization_surjective : Function.Surjective paramZ := by
  intro z
  exact ⟨(actualOriginalCoordinatePhase S.indices z.val,
    ⟨muA z.val,actualResidualAmbientMoment_mem Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z⟩),
    actualOriginalLevel_phase_parametrization Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z⟩

include h0 hCompact hq hPrim hCharts in
/-- ACTUAL path connectedness of the ORIGINAL level, with its old
subtype topology. No fiber connectedness or regular-locus restriction. -/
theorem actualOriginalLevel_pathConnectedSpace : PathConnectedSpace Z := by
  letI := actualOriginalCarrier_pathConnectedSpace Gamma normal bounds P S q hq
  letI : PathConnectedSpace (TD×P) := {
    nonempty := ⟨(1,⟨q,hq⟩)⟩
    joined := fun x y↦⟨(Path.pi (fun i : S.indices↦PathConnectedSpace.somePath (x.1 i) (y.1 i))).prod
      (PathConnectedSpace.somePath x.2 y.2)⟩ }
  exact (actualOriginalLevelParametrization_surjective Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).pathConnectedSpace
    (actualOriginalLevelParametrization_continuous Gamma normal bounds P S)

include h0 hCompact hq hPrim hCharts in
/-- ACTUAL path connectedness of the SAME original orbit quotient,
using its literal continuous surjective quotient projection. -/
theorem actualOriginalQuotient_pathConnectedSpace : PathConnectedSpace Q0 := by
  letI := actualOriginalLevel_pathConnectedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  exact (actualOriginalZeroQuotientProjection_surjective Gamma normal bounds Z0 P S).pathConnectedSpace
    (continuous_quotient_mk' : Continuous pi0)

include h0 hCompact hq hPrim hCharts in
theorem actualOriginalQuotient_connectedSpace : ConnectedSpace Q0 := by
  letI := actualOriginalQuotient_pathConnectedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  infer_instance

end CannasHarness.Chapter29OriginalLevelPathConnected
