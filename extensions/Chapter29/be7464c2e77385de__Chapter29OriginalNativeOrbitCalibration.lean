import CannasHarness.Chapter29OriginalKernelLieCalibration
import CannasHarness.Chapter29ActualZeroNativeOrbitCurves

/-! Calibrate the actual native original kernel action derivative
against the original real-normal kernel diagonal radian velocity. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29OriginalNativeOrbitCalibration
open CannasHarness.Smooth
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29ActualNormalKernelOneParameter
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalKernelCompactFreeAction
open CannasHarness.Chapter29NativeKernelExponential
open CannasHarness.Chapter29OriginalKernelLieCalibration
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29NativeLevelCharacteristicBridge
open CannasHarness.Chapter29ActualZeroNativeOrbitCurves
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))
local notation "N0" => OriginalNativeKernel Gamma normal Z0 S.indices
local notation "K0" => LinearMap.ker (actualOriginalRealNormalMap Gamma normal S.indices)
local notation "C0" => ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "HN" => CircleProductModel C0
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "Exp0" => actualOriginalKernelExp Gamma normal Z0 R0 h0 S.indices
local notation "F0" => actualOriginalKernelTorusHomeomorph Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts

local notation "HZ" => ActualKernelLevelModel Gamma normal S.indices
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "psi" => actualOriginalKernelZeroSmoothAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "e0" => actualOriginalKernelLieEquiv Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

/-- Actual native Lie action fundamental vector equals the previously
constructed ORIGINAL real-kernel velocity, via the TRUE Lie equivalence.
It is a native derivative identity INSIDE the same zero-level atlas. -/
theorem actualOriginalNativeFundamental_calibrated (z : Z) (v : K0) :
    letI := CSN
    letI := (B0).chartedSpace
    (psi).fundamental (e0 v) z=
      actualOriginalNativeFundamental Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z v := by
  letI := CSN
  letI := (B0).chartedSpace
  let o : N0→Z := fun g↦(psi).action g z
  have hoS : ContMDiff 𝓘(ℝ,HN) 𝓘(ℝ,HZ) ∞ o := (psi).smooth.comp (contMDiff_id.prodMk (contMDiff_const (c := z)))
  have ho := hoS.mdifferentiableAt (x := Exp0 0) (by simp)
  have he := (actualNativeKernelExp_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).mdifferentiableAt (x := (0 : K0)) (by simp)
  have ht : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,K0) (fun t : ℝ↦t•v) 0
      (ContinuousLinearMap.toSpanSingleton ℝ v) := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).hasFDerivAt).hasMFDerivAt
  have hf : HasMFDerivAt 𝓘(ℝ,K0) 𝓘(ℝ,HZ) (o∘Exp0) ((0 : ℝ)•v)
      ((mfderiv 𝓘(ℝ,HN) 𝓘(ℝ,HZ) o (Exp0 0)).comp
        (mfderiv 𝓘(ℝ,K0) 𝓘(ℝ,HN) Exp0 0)) := by
    rw [zero_smul]
    exact ho.hasMFDerivAt.comp (0 : K0) he.hasMFDerivAt
  have h := hf.comp (0 : ℝ) ht
  have hfun : (o∘Exp0)∘(fun t : ℝ↦t•v)=actualKernelZeroOrbitCurve Gamma normal bounds Z0 R0 h0 S.indices z v := rfl
  rw [hfun] at h
  have hOld := actualOriginalZeroOrbitCurve_hasMFDerivAt Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z v 0
  rw [actualKernelZeroOrbitCurve_zero] at hOld
  have hL := h.mfderiv.symm.trans hOld.mfderiv
  have h1 := congrArg (fun A : ℝ→L[ℝ]HZ↦A 1) hL
  change (mfderiv 𝓘(ℝ,HN) 𝓘(ℝ,HZ) o (Exp0 0))
    ((mfderiv 𝓘(ℝ,K0) 𝓘(ℝ,HN) Exp0 0) ((1 : ℝ)•v))=
      (1 : ℝ)•actualOriginalNativeFundamental Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z v at h1
  rw [one_smul,one_smul,actualNativeKernelExp_zero Gamma normal bounds Z0 R0 h0 P S] at h1
  exact h1

/-- EVERY true native Lie generator has the exact original real-kernel
velocity with the inverse calibrated coordinates; no generator is omitted. -/
theorem actualOriginalNativeFundamental_all (z : Z) (X : HN) :
    letI := CSN
    letI := (B0).chartedSpace
    (psi).fundamental X z=
      actualOriginalNativeFundamental Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z ((e0).symm X) := by
  letI := CSN
  letI := (B0).chartedSpace
  have h := actualOriginalNativeFundamental_calibrated Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z ((e0).symm X)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h

end CannasHarness.Chapter29OriginalNativeOrbitCalibration
