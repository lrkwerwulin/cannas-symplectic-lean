import CannasHarness.Chapter29OriginalKernelZeroManifold
import CannasHarness.Chapter29PredicateLevelNativeInclusion

/-! Native inclusion/tangent data for the EXACT previously constructed
actual regular-zero atlas. The chart families below are definitional
aliases of its frozen construction, not a second charted space. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29KernelZeroNativeTangentData
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29SmoothAmbientSubmersionChart
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29PredicateLevelGlobalAtlas
open CannasHarness.Chapter29PredicateLevelNativeInclusion
attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) (s : Finset I)
  (hR : ∀z : s→ℂ,actualRestrictedKernelMoment Gamma normal bounds s z=0→
    Function.Surjective (actualKernelMomentDifferential Gamma normal s z))

/-- EXACT old chart family, merely exposed for derivative calculations. -/
def actualZeroNativeChartFamily (z : ActualOriginalKernelZeroLevel Gamma normal bounds s) :
    SmoothAmbientSubmersionChart (actualContinuousKernelMoment Gamma normal bounds s)
      (actualKernelMomentDifferential Gamma normal s z.val) z.val :=
  smoothAmbientSubmersionChart _ _ z.val (actualKernelMoment_contDiff Gamma normal bounds s)
    (actualKernelMoment_hasFDerivAt Gamma normal bounds s z.val) (hR z.val z.property)

def actualZeroNativeCoordinateFamily (z : ActualOriginalKernelZeroLevel Gamma normal bounds s) :
    (actualKernelMomentDifferential Gamma normal s z.val).ker≃L[ℝ]ActualKernelLevelModel Gamma normal s :=
  actualKernelTangentFixedCoordinates Gamma normal s z.val (hR z.val z.property)

/-- Definitional equality to the FROZEN actual atlas. No compatibility
or replacement-atlas argument is presumed. -/
theorem actual_zero_native_atlas_is_same :
    (actualKernelZeroManifoldOfRegularity Gamma normal bounds s hR).chartedSpace=
      predicateLevelChartedSpace
        (fun x ↦ (actualContinuousKernelMoment_zero_iff Gamma normal bounds s x).symm)
        (fun z ↦ actualKernelMomentDifferential Gamma normal s z.val)
        (actualZeroNativeChartFamily Gamma normal bounds s hR)
        (actualZeroNativeCoordinateFamily Gamma normal bounds s hR) := rfl

theorem actualZeroInclusion_contMDiff :
    let B := actualKernelZeroManifoldOfRegularity Gamma normal bounds s hR
    letI := B.chartedSpace
    ContMDiff 𝓘(ℝ,ActualKernelLevelModel Gamma normal s) 𝓘(ℝ,s→ℂ) ∞
      (Subtype.val : ActualOriginalKernelZeroLevel Gamma normal bounds s→(s→ℂ)) :=
  predicateLevelInclusion_contMDiff
    (fun x ↦ (actualContinuousKernelMoment_zero_iff Gamma normal bounds s x).symm)
    (fun z ↦ actualKernelMomentDifferential Gamma normal s z.val)
    (actualZeroNativeChartFamily Gamma normal bounds s hR)
    (actualZeroNativeCoordinateFamily Gamma normal bounds s hR)

/-- Native TangentSpace of the EXACT old actual atlas, with actual
continuous-linear identification to the SAME original dnu kernel. -/
def actualZeroTangentKernelEquiv (z : ActualOriginalKernelZeroLevel Gamma normal bounds s) :
    let B := actualKernelZeroManifoldOfRegularity Gamma normal bounds s hR
    letI := B.chartedSpace
    TangentSpace 𝓘(ℝ,ActualKernelLevelModel Gamma normal s) z≃L[ℝ]
      (actualKernelMomentDifferential Gamma normal s z.val).ker :=
  predicateLevelTangentKernelEquiv
    (fun x ↦ (actualContinuousKernelMoment_zero_iff Gamma normal bounds s x).symm)
    (fun z ↦ actualKernelMomentDifferential Gamma normal s z.val)
    (actualZeroNativeChartFamily Gamma normal bounds s hR)
    (actualZeroNativeCoordinateFamily Gamma normal bounds s hR) z

theorem actualZeroInclusion_hasMFDerivAt (z : ActualOriginalKernelZeroLevel Gamma normal bounds s) :
    let B := actualKernelZeroManifoldOfRegularity Gamma normal bounds s hR
    letI := B.chartedSpace
    HasMFDerivAt 𝓘(ℝ,ActualKernelLevelModel Gamma normal s) 𝓘(ℝ,s→ℂ)
      (Subtype.val : ActualOriginalKernelZeroLevel Gamma normal bounds s→(s→ℂ)) z
      ((actualKernelMomentDifferential Gamma normal s z.val).ker.subtypeL.comp
        (actualZeroTangentKernelEquiv Gamma normal bounds s hR z).toContinuousLinearMap) :=
  predicateLevelInclusion_hasMFDerivAt
    (fun x ↦ (actualContinuousKernelMoment_zero_iff Gamma normal bounds s x).symm)
    (fun z ↦ actualKernelMomentDifferential Gamma normal s z.val)
    (actualZeroNativeChartFamily Gamma normal bounds s hR)
    (actualZeroNativeCoordinateFamily Gamma normal bounds s hR) z

theorem actualZeroTangentKernelEquiv_comp_inclusion (z : ActualOriginalKernelZeroLevel Gamma normal bounds s) :
    let B := actualKernelZeroManifoldOfRegularity Gamma normal bounds s hR
    letI := B.chartedSpace
    (actualKernelMomentDifferential Gamma normal s z.val).ker.subtypeL.comp
      (actualZeroTangentKernelEquiv Gamma normal bounds s hR z).toContinuousLinearMap=
      mfderiv 𝓘(ℝ,ActualKernelLevelModel Gamma normal s) 𝓘(ℝ,s→ℂ)
        (Subtype.val : ActualOriginalKernelZeroLevel Gamma normal bounds s→(s→ℂ)) z :=
  by
    letI := (actualKernelZeroManifoldOfRegularity Gamma normal bounds s hR).chartedSpace
    exact (actualZeroInclusion_hasMFDerivAt Gamma normal bounds s hR z).mfderiv.symm

theorem actualZeroInclusion_mfderiv_range (z : ActualOriginalKernelZeroLevel Gamma normal bounds s) :
    let B := actualKernelZeroManifoldOfRegularity Gamma normal bounds s hR
    letI := B.chartedSpace
    (mfderiv 𝓘(ℝ,ActualKernelLevelModel Gamma normal s) 𝓘(ℝ,s→ℂ)
      (Subtype.val : ActualOriginalKernelZeroLevel Gamma normal bounds s→(s→ℂ)) z).range=
        (actualKernelMomentDifferential Gamma normal s z.val).ker :=
  predicateLevelInclusion_mfderiv_range
    (fun x ↦ (actualContinuousKernelMoment_zero_iff Gamma normal bounds s x).symm)
    (fun z ↦ actualKernelMomentDifferential Gamma normal s z.val)
    (actualZeroNativeChartFamily Gamma normal bounds s hR)
    (actualZeroNativeCoordinateFamily Gamma normal bounds s hR) z

theorem actualZeroInclusion_mfderiv_injective (z : ActualOriginalKernelZeroLevel Gamma normal bounds s) :
    let B := actualKernelZeroManifoldOfRegularity Gamma normal bounds s hR
    letI := B.chartedSpace
    Function.Injective (mfderiv 𝓘(ℝ,ActualKernelLevelModel Gamma normal s) 𝓘(ℝ,s→ℂ)
      (Subtype.val : ActualOriginalKernelZeroLevel Gamma normal bounds s→(s→ℂ)) z) :=
  predicateLevelInclusion_mfderiv_injective
    (fun x ↦ (actualContinuousKernelMoment_zero_iff Gamma normal bounds s x).symm)
    (fun z ↦ actualKernelMomentDifferential Gamma normal s z.val)
    (actualZeroNativeChartFamily Gamma normal bounds s hR)
    (actualZeroNativeCoordinateFamily Gamma normal bounds s hR) z

end CannasHarness.Chapter29KernelZeroNativeTangentData
