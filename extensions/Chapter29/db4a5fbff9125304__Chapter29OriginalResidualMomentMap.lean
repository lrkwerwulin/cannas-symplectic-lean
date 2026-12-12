import CannasHarness.Chapter29OriginalResidualHamiltonian
import CannasHarness.Chapter29ResidualNativeLieEquiv

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29OriginalResidualMomentMap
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

/-- Actual dual transport by the INVERSE of the true native exponential
differential. The original D* moment is not silently retyped as HR*. -/
def actualResidualDualTransport :
    letI := standardCircleProductChartedSpace (Fin n);(D→L[ℝ]ℝ)→L[ℝ](HR→L[ℝ]ℝ) := by
  letI := standardCircleProductChartedSpace (Fin n)
  exact ({toFun := fun f : D→L[ℝ]ℝ↦f.comp (eR).symm.toContinuousLinearMap
          map_add' := by intro f g;ext X;rfl
          map_smul' := by intro c f;ext X;rfl} : (D→L[ℝ]ℝ)→ₗ[ℝ](HR→L[ℝ]ℝ)).toContinuousLinearMap
local notation "dualR" => actualResidualDualTransport Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

/-- Actual canonical native-Lie-dual valued moment, with explicit
calibration to the unchanged ORIGINAL D*-valued affine map. -/
def actualResidualNativeMoment (b : Q0) :
    letI := standardCircleProductChartedSpace (Fin n);HR→L[ℝ]ℝ :=
  letI := standardCircleProductChartedSpace (Fin n)
  dualR (muQ b)
local notation "muN" => actualResidualNativeMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

theorem actualResidualNativeMoment_calibration (b : Q0) (v : D) :
    letI := standardCircleProductChartedSpace (Fin n);muN b (eR v)=muQ b v := by
  letI := standardCircleProductChartedSpace (Fin n)
  change muQ b ((eR).symm ((eR) v))=muQ b v
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem actualResidualNativeMoment_generator (b : Q0) (v : D) :
    letI := standardCircleProductChartedSpace (Fin n);muN b (genR v)=muQ b v := by
  letI := standardCircleProductChartedSpace (Fin n)
  rw [actualResidualLieEquiv_generator,actualResidualNativeMoment_calibration]


/-- Exact native-dual image, with the proved differential dual
transport displayed. Original D*-valued image is EXACTLY P; it is
not silently identified with a subset of a different native dual. -/
theorem actualResidualNativeMoment_image :
    letI := standardCircleProductChartedSpace (Fin n);Set.range muN=dualR '' P := by
  letI := standardCircleProductChartedSpace (Fin n)
  have hImage := actualOriginalResidualMoment_image Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  ext xi
  constructor
  · rintro ⟨b,rfl⟩
    refine ⟨muQ b,?_,rfl⟩
    exact (congrArg (fun T : Set (D→L[ℝ]ℝ)↦muQ b∈T) hImage).mp ⟨b,rfl⟩
  · rintro ⟨xi,hxi,hEq⟩
    have hx : xi∈Set.range muQ := (congrArg (fun T : Set (D→L[ℝ]ℝ)↦xi∈T) hImage).mpr hxi
    obtain ⟨b,rfl⟩ := hx
    exact ⟨b,hEq⟩

/-- True native smoothness into the actual native Lie dual. -/
theorem actualResidualNativeMoment_contMDiff :
    letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ;
    ContMDiff 𝓘(ℝ,HQ) 𝓘(ℝ,HR→L[ℝ]ℝ) ∞ muN := by
  letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ
  exact (dualR).contDiff.contMDiff.comp
    (actualOriginalResidualMoment_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts)

/-- True adjoint derivative of the ACTUAL abelian residual torus. -/
theorem actualResidualNativeAdjoint (g : TR) (X : HR) :
    letI := standardCircleProductChartedSpace (Fin n);letI := standardCircleProductLieGroup (Fin n);
    adjointAtOne (D := HR) g X=X := by
  letI := standardCircleProductChartedSpace (Fin n)
  letI := standardCircleProductLieGroup (Fin n)
  have hFun : (fun h : TR↦g*h*g⁻¹)=id := by
    funext h
    change g*h*g⁻¹=h
    rw [mul_comm g h,mul_assoc,mul_inv_cancel,mul_one]
  unfold adjointAtOne
  rw [hFun,mfderiv_id]
  rfl

/-- CANONICAL IsMomentMap for EVERY actual native Lie direction,
with true smoothness, genuine full Hamiltonian differential equation
and native adjoint equivariance. No moment-map witness is input. -/
theorem actualResidualNativeMoment_isMomentMap :
    letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ;
    letI := standardCircleProductLieGroup (Fin n)
    letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    IsMomentMap psiR omegaQ muN := by
  letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ
  letI := standardCircleProductLieGroup (Fin n)
  letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  refine ⟨actualResidualNativeMoment_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts,?_,?_⟩
  · intro X b u
    have h := actualResidualHamiltonian_native_equation Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts ((eR).symm X) b u
    rw [actualResidualLieEquiv_generator,ContinuousLinearEquiv.apply_symm_apply] at h
    change mfderiv 𝓘(ℝ,HQ) 𝓘(ℝ,ℝ) (fun x : Q0↦muQ x ((eR).symm X)) b u=_
    exact h
  · intro g b X
    rw [actualResidualNativeAdjoint]
    change muQ ((psiR).action g b) ((eR).symm X)=muQ b ((eR).symm X)
    exact congrArg (fun f : D→L[ℝ]ℝ↦f ((eR).symm X))
      (actualOriginalResidualMoment_fullAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
        (actualResidualTorusSection Gamma normal bounds P S hCompact q hq hPrim hCharts g) b)

/-- Genuine Hamiltonian residual torus action on the ENTIRE SAME
original compact quotient, for the EXACT frozen reduced SymplecticForm. -/
theorem actualResidualNativeAction_isHamiltonian :
    letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ;
    letI := standardCircleProductLieGroup (Fin n)
    letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    (psiR).IsHamiltonian omegaQ := by
  letI := CSN;letI := standardCircleProductChartedSpace (Fin n);letI := (B0).chartedSpace;letI := CSQ
  letI := standardCircleProductLieGroup (Fin n)
  letI := actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  exact ⟨actualResidualTorusAction_symplectic Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts,
    muN,actualResidualNativeMoment_isMomentMap Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts⟩

end CannasHarness.Chapter29OriginalResidualMomentMap
