import CannasHarness.Chapter29NativeLevelCharacteristicBridge
import CannasHarness.Chapter29PredicateLevelNativeMaps

/-! The original one-parameter kernel orbit is now a truly native
smooth curve INSIDE the literal zero-level manifold with the unchanged
frozen atlas, at every real time. Velocities remain literal radians. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29ActualZeroNativeOrbitCurves
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29KernelHamiltonianTensor
open CannasHarness.Chapter29ActualNormalKernelOneParameter
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29KernelZeroNativeTangentData
open CannasHarness.Chapter29OriginalZeroNativeTangents
open CannasHarness.Chapter29NativeLevelCharacteristicBridge
open CannasHarness.Chapter29PredicateLevelNativeMaps
attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))

/-- Literal original diagonal kernel orbit, restricted by its proved
moment invariance. No new manifold, action or curve witness. -/
def actualKernelZeroOrbitCurve (s : Finset I)
    (z : ActualOriginalKernelZeroLevel Gamma normal bounds s)
    (v : (actualOriginalRealNormalMap Gamma normal s).ker) (t : ℝ) :
    ActualOriginalKernelZeroLevel Gamma normal bounds s :=
  ⟨actualKernelOrbitCurve Gamma normal Z0 R0 h0 s v z.val t,by
    rw [actualKernelOrbitCurve_moment_invariant];exact z.property⟩

theorem actualKernelZeroOrbitCurve_value (s : Finset I)
    (z : ActualOriginalKernelZeroLevel Gamma normal bounds s)
    (v : (actualOriginalRealNormalMap Gamma normal s).ker) (t : ℝ) :
    (actualKernelZeroOrbitCurve Gamma normal bounds Z0 R0 h0 s z v t).val=
      actualKernelOrbitCurve Gamma normal Z0 R0 h0 s v z.val t := rfl

theorem actualKernelZeroOrbitCurve_zero (s : Finset I)
    (z : ActualOriginalKernelZeroLevel Gamma normal bounds s)
    (v : (actualOriginalRealNormalMap Gamma normal s).ker) :
    actualKernelZeroOrbitCurve Gamma normal bounds Z0 R0 h0 s z v 0=z := by
  apply Subtype.ext
  change (actualOriginalKernelOneParameter Gamma normal Z0 R0 h0 s v 0).val•z.val=z.val
  rw [actualOriginalKernelOneParameter_zero]
  exact one_smul _ _

/-- New all-real-time ambient jet, strengthening the old identity-time
jet but keeping exactly the original diagonal exponential and sign. -/
theorem actualKernelOrbitCurve_hasDerivAt (s : Finset I)
    (v : (actualOriginalRealNormalMap Gamma normal s).ker) (z : s→ℂ) (t : ℝ) :
    HasDerivAt (actualKernelOrbitCurve Gamma normal Z0 R0 h0 s v z)
      (actualKernelFundamental Gamma normal s
        (actualKernelOrbitCurve Gamma normal Z0 R0 h0 s v z t) v) t := by
  apply hasFDerivAtFilter_pi'.mpr
  intro i
  change HasDerivAt (fun r : ℝ↦actualKernelOrbitCurve Gamma normal Z0 R0 h0 s v z r i)
    (actualKernelFundamental Gamma normal s
      (actualKernelOrbitCurve Gamma normal Z0 R0 h0 s v z t) v i) t
  have h := ((((hasDerivAt_id t).mul_const (v.val i)).ofReal_comp.mul_const Complex.I).cexp).mul_const (z i)
  convert! h using 1
  rw [actualKernelFundamental_value,actualKernelOrbitCurve_value]
  simp only [id_eq,one_mul]
  ring

variable [FiniteDimensional ℝ D]

/-- Genuine native C-infinity for the level-valued original orbit,
using exact old global atlas and derived original regularity. -/
theorem actualOriginalZeroOrbitCurve_contMDiff
    (z : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices)
    (v : (actualOriginalRealNormalMap Gamma normal S.indices).ker) :
    let B := actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
    letI := B.chartedSpace
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices) ∞
      (actualKernelZeroOrbitCurve Gamma normal bounds Z0 R0 h0 S.indices z v) := by
  exact predicateLevelMap_contMDiff
    (fun x↦(actualContinuousKernelMoment_zero_iff Gamma normal bounds S.indices x).symm)
    (fun q↦actualKernelMomentDifferential Gamma normal S.indices q.val)
    (actualZeroNativeChartFamily Gamma normal bounds S.indices
      (actualOriginalZeroRegularity Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts))
    (actualZeroNativeCoordinateFamily Gamma normal bounds S.indices
      (actualOriginalZeroRegularity Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts))
    𝓘(ℝ,ℝ) _ (actualKernelOrbitCurve_contDiff Gamma normal Z0 R0 h0 S.indices v z.val).contMDiff

/-- Full native manifold derivative of the ACTUAL level-valued orbit
at EVERY real time. The target is the genuine native tangent space,
with true inclusion pushforward i*v*z, not an ambient-only assertion. -/
theorem actualOriginalZeroOrbitCurve_hasMFDerivAt
    (z : ActualOriginalKernelZeroLevel Gamma normal bounds S.indices)
    (v : (actualOriginalRealNormalMap Gamma normal S.indices).ker) (t : ℝ) :
    let B := actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
    letI := B.chartedSpace
    HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ActualKernelLevelModel Gamma normal S.indices)
      (actualKernelZeroOrbitCurve Gamma normal bounds Z0 R0 h0 S.indices z v) t
      (ContinuousLinearMap.toSpanSingleton ℝ
        (actualOriginalNativeFundamental Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
          (actualKernelZeroOrbitCurve Gamma normal bounds Z0 R0 h0 S.indices z v t) v)) := by
  exact predicateLevelCurve_hasMFDerivAt
    (fun x↦(actualContinuousKernelMoment_zero_iff Gamma normal bounds S.indices x).symm)
    (fun q↦actualKernelMomentDifferential Gamma normal S.indices q.val)
    (actualZeroNativeChartFamily Gamma normal bounds S.indices
      (actualOriginalZeroRegularity Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts))
    (actualZeroNativeCoordinateFamily Gamma normal bounds S.indices
      (actualOriginalZeroRegularity Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts))
    (actualKernelZeroOrbitCurve Gamma normal bounds Z0 R0 h0 S.indices z v)
    (actualKernelOrbitCurve_contDiff Gamma normal Z0 R0 h0 S.indices v z.val) t _
    (actualKernelOrbitCurve_hasDerivAt Gamma normal Z0 R0 h0 S.indices v z.val t)
    (actual_kernel_fundamental_tangent Gamma normal S.indices _ v)

end CannasHarness.Chapter29ActualZeroNativeOrbitCurves
