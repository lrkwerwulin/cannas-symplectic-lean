import NativeRelativeFormLocal
import NativeDHSmoothParameterHigher

/-! The actual relative Poincaré primitive for the product-chart portion
of Cannas Lemma 30.6 is C∞ on the original open strip. Only actual values
along the normal segment are used. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff Interval
open NativeRelativeFormHomotopy
namespace NativeDHRelativeSmoothPrimitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual integrand is jointly smooth on the closed time interval;
the support clipping used for continuity of integrals plays no role in
this differentiability. -/
theorem contDiffOn_relative_integrand {U : Set E} (R : End E)
    (B : E → BilinearForm E) (hS : HomotopyStable R U) (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (fun q : E × ℝ ↦ integrand B R q.1 q.2)
      (U ×ˢ NativeDHSmoothParameterIntegral.I) := by
  letI : IsBoundedSMul ℝ (End E) :=
    IsBoundedSMul.of_norm_smul_le fun r x ↦ opNorm_smul_le r x
  have hP : ContDiff ℝ ∞ (fun q : E × ℝ ↦ pathMap R q.2) :=
    contDiff_const.add (contDiff_snd.smul contDiff_const)
  have hPx : ContDiff ℝ ∞ (fun q : E × ℝ ↦ pathMap R q.2 q.1) :=
    hP.clm_apply contDiff_fst
  have hM : ContDiff ℝ ∞ (fun q : E × ℝ ↦ move R q.1) :=
    (move R).contDiff.comp contDiff_fst
  have hBB : ContDiffOn ℝ ∞ (fun q : E × ℝ ↦ B (pathMap R q.2 q.1))
      (U ×ˢ NativeDHSmoothParameterIntegral.I) :=
    hB.comp hPx.contDiffOn (fun q hq ↦ hS q.1 hq.1 q.2 hq.2)
  exact (hBB.clm_apply hM.contDiffOn).clm_comp hP.contDiffOn

/-- Actual smoothness of the true integral primitive on the actual
homotopy-stable chart, with no extension assumption. -/
theorem contDiffOn_smooth_relative_primitive {U : Set E} (hU : IsOpen U) (R : End E)
    (B : E → BilinearForm E) (hS : HomotopyStable R U) (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (oneForm B R) U :=
  NativeDHSmoothParameterHigher.contDiffOn_parameter_integral hU
    (fun q : E × ℝ ↦ integrand B R q.1 q.2) (contDiffOn_relative_integrand R B hS hB)

end NativeDHRelativeSmoothPrimitive
