import CannasHarness.Chapter29BookUnitPeriod
import CannasHarness.Chapter29NonzeroSymplecticScale

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29BookResidualNormalization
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

/-- A DIFFERENT explicit form, Omega/(2pi), on the SAME original Q.
The accepted radian Omega is not overwritten or silently reinterpreted. -/
def actualBookReducedSymplecticForm :
    letI := CSN;letI := (B0).chartedSpace;letI := CSQ
    letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    SymplecticForm HQ Q0 := by
  letI := CSN;letI := (B0).chartedSpace;letI := CSQ
  letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  exact nonzeroSymplecticScale aB (inv_ne_zero (by positivity)) omegaQ
local notation "omegaB" => actualBookReducedSymplecticForm Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

theorem actualBookReducedSymplecticForm_scale :
    letI := CSN;letI := (B0).chartedSpace;letI := CSQ
    letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    (omegaB).form=aB•(omegaQ).form := rfl

/-- Correctly calibrated NATIVE dual moment: its scale also changes.
The original D*-valued affine moment muQ itself is unchanged. -/
def actualBookResidualNativeMoment (b : Q0) :
    letI := standardCircleProductChartedSpace (Fin n);HR→L[ℝ]ℝ :=
  letI := standardCircleProductChartedSpace (Fin n)
  aB•muN b
local notation "muB" => actualBookResidualNativeMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

/-- Explicit calibration of the unchanged ORIGINAL covector values
to the ACTUAL period-one native generator. -/
theorem actualBookResidualNativeMoment_calibration (b : Q0) (v : D) :
    letI := standardCircleProductChartedSpace (Fin n);muB b (genB v)=muQ b v := by
  letI := standardCircleProductChartedSpace (Fin n)
  rw [actualBookResidualNativeGenerator_scale]
  change aB*(muN b (cB•genR v))=muQ b v
  rw [map_smul,smul_eq_mul,actualResidualNativeMoment_generator]
  have hc : cB≠0 := by positivity
  field_simp [hc]

/-- FULL canonical native moment-map theorem for the ACTUAL scaled
form/native moment, not only for selected basis directions. -/
theorem actualBookResidualNativeMoment_isMomentMap :
    letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ
    letI := standardCircleProductLieGroup (Fin n)
    letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    IsMomentMap psiR omegaB muB := by
  letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ
  letI := standardCircleProductLieGroup (Fin n)
  letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  exact actualMomentMap_nonzeroScale aB (inv_ne_zero (by positivity)) omegaQ psiR muN
    (actualResidualNativeMoment_isMomentMap Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts)

/-- Genuine Hamiltonian residual action on the SAME original Q with
its EXPLICIT book-scaled form, keeping the actual action unchanged. -/
theorem actualBookResidualAction_isHamiltonian :
    letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ
    letI := standardCircleProductLieGroup (Fin n)
    letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    (psiR).IsHamiltonian omegaB := by
  letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ
  letI := standardCircleProductLieGroup (Fin n)
  letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  exact actualHamiltonianAction_nonzeroScale aB (inv_ne_zero (by positivity)) omegaQ psiR
    (actualResidualNativeAction_isHamiltonian Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts)

/-- Exact ALL-Q Hamiltonian equation with original unchanged muQ,
the ACTUAL unit-period generator,and Omega/(2pi). -/
theorem actualBookResidualHamiltonian_equation (v : D) (b : Q0) (u : HQ) :
    letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ
    letI := standardCircleProductLieGroup (Fin n)
    letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    mfderiv 𝓘(ℝ,HQ) 𝓘(ℝ,ℝ) (fun x : Q0↦muQ x v) b u=
      Form.eval₂ (omegaB).form b ((psiR).fundamental (genB v) b) u := by
  letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ
  letI := standardCircleProductLieGroup (Fin n)
  letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  have h := (actualBookResidualNativeMoment_isMomentMap Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).hamiltonian (genB v) b u
  have heq : (fun x : Q0↦muB x (genB v))=(fun x : Q0↦muQ x v) :=
    funext (fun x↦actualBookResidualNativeMoment_calibration Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts x v)
  rw [heq] at h
  exact h

/-- Actual full canonical generator package with the SAME original
muQ component and genuine period-one jet, no generator supplied. -/
theorem actualBookResidualHamiltonian_withGenerator (v : D) :
    letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ
    letI := standardCircleProductLieGroup (Fin n)
    letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    (psiR).IsHamiltonianWithGenerator omegaB (genB v) := by
  letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ
  letI := standardCircleProductLieGroup (Fin n)
  letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  exact ⟨(actualBookResidualAction_isHamiltonian Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).1,
    (fun x : Q0↦muQ x v),
    actualResidualHamiltonian_component_smooth Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v,
    actualBookResidualHamiltonian_equation Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v⟩

/-- Literal scaled reduction identity on the unchanged original level:
pi*Omega_book=(1/(2pi))*j*omega0. No unproved level-dilation atlas is
silently assumed in this exact SAME-Q rescaling route. -/
theorem actualBookReducedSymplecticForm_pullback :
    letI := CSN;letI := (B0).chartedSpace;letI := CSQ
    letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    Form.pullback (E := HZ) pi0 (omegaB).form=
      aB•Form.pullback (E := HZ) (Subtype.val : Z→S.indices→ℂ) (actualComplexStandardForm S.indices) := by
  letI := CSN;letI := (B0).chartedSpace;letI := CSQ
  letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  exact congrArg (fun A : Form HZ Z 2↦aB•A)
    (actualOriginalReducedSymplecticForm_pullback Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts)

/-- Exact native-dual image with the explicit rescaled dual transport.
The ORIGINAL D*-valued image remains P by the unchanged old theorem. -/
theorem actualBookResidualNativeMoment_image :
    letI := standardCircleProductChartedSpace (Fin n)
    Set.range muB=(fun xi : D→L[ℝ]ℝ↦aB•dualR xi) '' P := by
  letI := standardCircleProductChartedSpace (Fin n)
  have hImage := actualOriginalResidualMoment_image Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  ext xi
  constructor
  · rintro ⟨b,rfl⟩
    refine ⟨muQ b,?_,rfl⟩
    exact (congrArg (fun T : Set (D→L[ℝ]ℝ)↦muQ b∈T) hImage).mp ⟨b,rfl⟩
  · rintro ⟨eta,heta,hEq⟩
    have he : eta∈Set.range muQ := (congrArg (fun T : Set (D→L[ℝ]ℝ)↦eta∈T) hImage).mpr heta
    obtain ⟨b,rfl⟩ := he
    exact ⟨b,hEq⟩

end CannasHarness.Chapter29BookResidualNormalization
