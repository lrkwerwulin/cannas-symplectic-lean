import CannasHarness.CodexAIGCChapter29NativeHirzebruchCircleDifferential
import CannasHarness.CodexAIGCMomentMaps
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! Actual exponential tangent coordinates of the product Lie
group and their identification with the earlier orbit velocities. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

open scoped Manifold ContDiff
open CannasHarness.Smooth

namespace CannasHarness.Delzant.Ch29Hirzebruch

local notation "Iℝ" => 𝓘(ℝ,ℝ)
local notation "I𝕋" => 𝓘(ℝ,HirzLieModel)
local notation "I𝔸" => 𝓘(ℝ,HirzAmbient)

def hirzTorusAngleEquiv : (ℝ × ℝ) ≃L[ℝ] HirzLieModel :=
  hirzCircleAngleEquiv.prodCongr hirzCircleAngleEquiv

theorem hirzTorusAngleEquiv_apply (a b : ℝ) :
    hirzTorusAngleEquiv (a,b) = (hirzCircleAngleD a,hirzCircleAngleD b) := rfl

private def hirzAngleSlope (a : ℝ) : ℝ →L[ℝ] ℝ :=
  a • ContinuousLinearMap.id ℝ ℝ

private theorem hirzCircleCurve_hasMFDerivAt (a : ℝ) :
    HasMFDerivAt Iℝ (𝓡 1) (fun t : ℝ ↦ Circle.exp (a*t)) 0
      (hirzCircleAngleD.comp (hirzAngleSlope a)) := by
  have e : ContMDiff Iℝ (𝓡 1) ∞ Circle.exp := contMDiff_circleExp
  have h := ((e.mdifferentiable (by simp)) (0:ℝ)).hasMFDerivAt
  have ha : HasFDerivAt (hirzAngleSlope a : ℝ → ℝ) (hirzAngleSlope a) 0 :=
    (hirzAngleSlope a).hasFDerivAt
  have ha0 : hirzAngleSlope a 0 = 0 := map_zero _
  have he : HasMFDerivAt Iℝ (𝓡 1) Circle.exp (hirzAngleSlope a 0) hirzCircleAngleD := by
    rw [ha0]
    exact h
  exact he.comp 0 ha.hasMFDerivAt

set_option backward.isDefEq.respectTransparency false in
theorem hirzTorusCurve_angle (a b : ℝ) :
    mfderiv Iℝ I𝕋 (hirzTorusCurve a b) 0 (1:ℝ) = hirzTorusAngleEquiv (a,b) := by
  let L := (hirzCircleAngleD.comp (hirzAngleSlope a)).prod
    (hirzCircleAngleD.comp (hirzAngleSlope b))
  have h : HasMFDerivAt Iℝ I𝕋 (hirzTorusCurve a b) 0 L := by
    rw [hirzLie_model_prod]
    exact (hirzCircleCurve_hasMFDerivAt a).prodMk (hirzCircleCurve_hasMFDerivAt b)
  have he := congrArg (fun C : ℝ →L[ℝ] HirzLieModel ↦ C 1) h.mfderiv
  refine he.trans ?_
  rw [hirzTorusAngleEquiv_apply]
  change (hirzCircleAngleD (a*1),hirzCircleAngleD (b*1)) =
    (hirzCircleAngleD a,hirzCircleAngleD b)
  rw [mul_one,mul_one]

theorem hirzTorusCurve_contMDiff (a b : ℝ) : ContMDiff Iℝ I𝕋 ∞ (hirzTorusCurve a b) := by
  rw [hirzLie_model_prod]
  have e : ContMDiff Iℝ (𝓡 1) ∞ Circle.exp := contMDiff_circleExp
  exact (e.comp (hirzAngleSlope a).contDiff.contMDiff).prodMk
    (e.comp (hirzAngleSlope b).contDiff.contMDiff)

theorem hirzTorusCurve_zero (a b : ℝ) : hirzTorusCurve a b 0 = 1 := by
  unfold hirzTorusCurve
  rw [mul_zero,mul_zero,Circle.exp_zero]
  rfl

theorem hirzNativeOrbit_contMDiff (n : ℕ) (z : HirzAmbient) :
    ContMDiff I𝕋 I𝔸 ∞ (fun g : HirzTorus ↦ (hirzNativeAction n).action g z) := by
  have h : ContMDiff I𝕋 ((I𝕋).prod I𝔸) ∞ (fun g : HirzTorus ↦ (g,z)) :=
    contMDiff_id.prodMk contMDiff_const
  exact (hirzNativeAction n).smooth.comp h

/-- The actual fundamental vector field in the native package is
the earlier true derivative of the explicitly weighted orbit. -/
theorem hirzNativeFundamental_angle (n : ℕ) (a b : ℝ) (z : HirzAmbient) :
    (hirzNativeAction n).fundamental (hirzTorusAngleEquiv (a,b)) z =
      hirzInfinitesimal n a b z := by
  let f : HirzTorus → HirzAmbient := fun g ↦ (hirzNativeAction n).action g z
  have h := mfderiv_comp_of_eq
    (((hirzNativeOrbit_contMDiff n z).mdifferentiable (by simp)) (1:HirzTorus))
    (((hirzTorusCurve_contMDiff a b).mdifferentiable (by simp)) (0:ℝ))
    (hirzTorusCurve_zero a b)
  have hv := congrArg (fun L : ℝ →L[ℝ] HirzAmbient ↦ L 1) h
  rw [mfderiv_eq_fderiv,hirzTorusCurve_zero] at hv
  change fderiv ℝ (f ∘ hirzTorusCurve a b) 0 1 =
    mfderiv I𝕋 I𝔸 f 1 (mfderiv Iℝ I𝕋 (hirzTorusCurve a b) 0 (1:ℝ)) at hv
  rw [hirzTorusCurve_angle] at hv
  exact hv.symm.trans (hirzOrbit_deriv_zero n a b z)

end CannasHarness.Delzant.Ch29Hirzebruch
