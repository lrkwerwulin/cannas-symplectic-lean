import CannasHarness.Chapter29OriginalQuotientCharacteristic

/-! Actual kernel(dpi) equals the actual native orbit directions and
the radical of the original level-restricted omega0 tensor. No new
reduced differential form is claimed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch23MomentImage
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
open CannasHarness.Chapter29OriginalKernelLieCalibration
open CannasHarness.Chapter29OriginalNativeOrbitCalibration
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29NativeLevelCharacteristicBridge
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalZeroNativeSubmersion
open CannasHarness.Chapter29ActualNormalKernelOneParameter
open CannasHarness.Chapter29NativeKernelExponential
open CannasHarness.Chapter29OriginalQuotientCharacteristic
namespace CannasHarness.RawOriginalLieCalibration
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

local notation "K0" => LinearMap.ker (actualOriginalRealNormalMap Gamma normal S.indices)
local notation "e0" => actualOriginalKernelLieEquiv Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts


example : letI := CSN
    ContMDiff 𝓘(ℝ,K0) 𝓘(ℝ,HN) ∞ (actualOriginalKernelExp Gamma normal Z0 R0 h0 S.indices) :=
  actualNativeKernelExp_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : actualOriginalKernelExp Gamma normal Z0 R0 h0 S.indices 0=(1 : N0) :=
  actualNativeKernelExp_zero Gamma normal bounds Z0 R0 h0 P S
example : Function.Surjective (actualOriginalRealNormalMap Gamma normal S.indices) :=
  actualOriginalRealNormalMap_surjective Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : Module.finrank ℝ K0=Module.finrank ℝ HN :=
  actualOriginalNativeLie_finrank Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : letI := CSN
    Function.Injective (actualNativeKernelExpDifferential Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts) :=
  actualNativeKernelExpDifferential_injective Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example (v : K0) : letI := CSN
    mfderiv 𝓘(ℝ,HN) 𝓘(ℝ,S.indices→ℂ) (fun g : N0↦fun j↦(g.val j : ℂ)) 1
      (actualNativeKernelExpDifferential Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v)=
        fun j↦Complex.I*(v.val j : ℂ) :=
  actualNativeKernelExpDifferential_complex Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v
example : letI := CSN
    Nonempty (K0≃L[ℝ]TangentSpace 𝓘(ℝ,HN) (1 : N0)) := ⟨e0⟩
example (v : K0) : letI := CSN
    e0 v=actualNativeKernelExpDifferential Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v :=
  actualOriginalKernelLieEquiv_apply Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v
example (v : K0) : letI := CSN
    (e0).symm (e0 v)=v := by
  letI := CSN
  exact ContinuousLinearEquiv.symm_apply_apply e0 v
example (X : HN) : letI := CSN
    e0 ((e0).symm X)=X := by
  letI := CSN
  exact ContinuousLinearEquiv.apply_symm_apply e0 X
example (X : HN) : letI := CSN
    mfderiv 𝓘(ℝ,HN) 𝓘(ℝ,S.indices→ℂ) (fun g : N0↦fun j↦(g.val j : ℂ)) 1 X=
      fun j↦Complex.I*(((e0).symm X).val j : ℂ) :=
  actualOriginalKernelLieEquiv_symm_complex Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts X
example (z : Z) (v : K0) : letI := CSN
    letI := (B0).chartedSpace
    (psi).fundamental (e0 v) z=
      actualOriginalNativeFundamental Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z v :=
  actualOriginalNativeFundamental_calibrated Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z v
example (z : Z) (X : HN) : letI := CSN
    letI := (B0).chartedSpace
    (psi).fundamental X z=
      actualOriginalNativeFundamental Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z ((e0).symm X) :=
  actualOriginalNativeFundamental_all Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z X
example (z : Z) (X : HN) : letI := CSN
    letI := (B0).chartedSpace
    mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,S.indices→ℂ) (Subtype.val : Z→S.indices→ℂ) z ((psi).fundamental X z)=
      actualKernelFundamental Gamma normal S.indices z.val ((e0).symm X) := by
  letI := CSN
  letI := (B0).chartedSpace
  rw [actualOriginalNativeFundamental_all,actualOriginalNativeFundamental_pushforward]
example (z : Z) (X : HN) (w : S.indices→ℂ) : letI := CSN
    letI := (B0).chartedSpace
    actualComplexStandardOmega S.indices
      (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,S.indices→ℂ) (Subtype.val : Z→S.indices→ℂ) z ((psi).fundamental X z)) w=
      actualKernelMomentDifferential Gamma normal S.indices z.val w ((e0).symm X) := by
  letI := CSN
  letI := (B0).chartedSpace
  rw [actualOriginalNativeFundamental_all,actualOriginalNativeFundamental_pushforward,actual_kernel_hamiltonian_identity]
example (z : Z) : letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z).toLinearMap.ker=
      (mfderiv 𝓘(ℝ,HN) 𝓘(ℝ,HZ) (fun g : N0↦(psi).action g z) 1).toLinearMap.range :=
  actualOriginalProjection_kernel_nativeOrbit Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z
example (z : Z) (u : letI := (B0).chartedSpace;TangentSpace 𝓘(ℝ,HZ) z) : letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z u=0 ↔
      ∃v : K0,actualOriginalNativeFundamental Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z v=u :=
  actualOriginalProjection_kernel_realOrbit_iff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z u
example (z : Z) (u : letI := (B0).chartedSpace;TangentSpace 𝓘(ℝ,HZ) z) : letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z u=0 ↔
      ∀w : TangentSpace 𝓘(ℝ,HZ) z,
        actualComplexStandardOmega S.indices
          (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,S.indices→ℂ) (Subtype.val : Z→S.indices→ℂ) z u)
          (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,S.indices→ℂ) (Subtype.val : Z→S.indices→ℂ) z w)=0 :=
  actualOriginalProjection_kernel_characteristic_iff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z u
example (z0 : Z) :
    let q0 := actualOriginalLevelMomentBase Gamma normal bounds P S z0
    let hq0 := actualOriginalLevelMomentBase_mem Gamma normal bounds P S z0
    letI := actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q0 hq0 hPrim hCharts
    Nonempty (K0≃L[ℝ]TangentSpace
      𝓘(ℝ,CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q0 hq0 hPrim hCharts)) (1 : N0)) :=
  ⟨actualOriginalKernelLieEquiv Gamma normal bounds Z0 R0 h0 P S hCompact
    (actualOriginalLevelMomentBase Gamma normal bounds P S z0)
    (actualOriginalLevelMomentBase_mem Gamma normal bounds P S z0) hPrim hCharts⟩
end CannasHarness.RawOriginalLieCalibration

#print axioms CannasHarness.Chapter29NativeKernelExponential.actualNativeKernelExp_contMDiff
#print axioms CannasHarness.Chapter29NativeKernelExponential.actualNativeKernelExp_zero
#print axioms CannasHarness.Chapter29NativeKernelExponential.actualNativeKernelExpDifferential
#print axioms CannasHarness.Chapter29NativeKernelExponential.actualNativeKernelExpDifferential_complex
#print axioms CannasHarness.Chapter29NativeKernelExponential.actualNativeKernelExpDifferential_injective
#print axioms CannasHarness.Chapter29OriginalKernelLieCalibration.actualOriginalRealNormalMap_surjective
#print axioms CannasHarness.Chapter29OriginalKernelLieCalibration.actualOriginalNativeLie_finrank
#print axioms CannasHarness.Chapter29OriginalKernelLieCalibration.actualOriginalKernelLieEquiv
#print axioms CannasHarness.Chapter29OriginalKernelLieCalibration.actualOriginalKernelLieEquiv_apply
#print axioms CannasHarness.Chapter29OriginalKernelLieCalibration.actualOriginalKernelLieEquiv_symm_complex
#print axioms CannasHarness.Chapter29OriginalNativeOrbitCalibration.actualOriginalNativeFundamental_calibrated
#print axioms CannasHarness.Chapter29OriginalNativeOrbitCalibration.actualOriginalNativeFundamental_all
#print axioms CannasHarness.Chapter29OriginalQuotientCharacteristic.actualOriginalProjection_kernel_nativeOrbit
#print axioms CannasHarness.Chapter29OriginalQuotientCharacteristic.actualOriginalProjection_kernel_realOrbit_iff
#print axioms CannasHarness.Chapter29OriginalQuotientCharacteristic.actualOriginalProjection_kernel_characteristic_iff
