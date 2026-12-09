import CannasHarness.CodexAIGCChapter29NativeHirzebruchLieAction
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The true differential of the real angle exponential at zero
is a continuous linear isomorphism onto the actual Lie tangent
space of the Mathlib circle, in its original manifold chart. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

open scoped Manifold ContDiff
open CannasHarness.Smooth

namespace CannasHarness.Delzant.Ch29Hirzebruch

/-- The actual manifold derivative, not a choice of orientation
or a standalone tangent-space identification. -/
def hirzCircleAngleD : ℝ →L[ℝ] HirzCircleModel :=
  mfderiv 𝓘(ℝ,ℝ) (𝓡 1) Circle.exp 0

theorem hirzCircleCoeD_angle :
    mfderiv (𝓡 1) 𝓘(ℝ,ℂ) (fun g : Circle ↦ (g:ℂ)) 1 (hirzCircleAngleD 1) =
      Complex.I := by
  have hs : ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ Circle.exp := contMDiff_circleExp
  have h := mfderiv_comp_of_eq
    ((hirzCircleCoe_contMDiff.mdifferentiable (by simp)) (1:Circle))
    ((hs.mdifferentiable (by simp)) (0:ℝ)) Circle.exp_zero
  have hval := congrArg (fun L : ℝ →L[ℝ] ℂ ↦ L 1) h
  rw [mfderiv_eq_fderiv,Circle.exp_zero] at hval
  have hd : HasDerivAt (fun t : ℝ ↦ (Circle.exp t : ℂ)) Complex.I 0 := by
    have ha := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp
    simpa only [Circle.coe_exp,Complex.ofRealCLM_apply,Complex.ofReal_one,Complex.ofReal_zero,
      zero_mul,Complex.exp_zero,one_mul] using ha
  have hd' : fderiv ℝ ((fun g : Circle ↦ (g:ℂ)) ∘ Circle.exp) 0 1 = Complex.I :=
    hd.deriv
  unfold hirzCircleAngleD
  exact hval.symm.trans hd'

theorem hirzCircleAngleD_one_ne : hirzCircleAngleD 1 ≠ 0 := by
  intro h
  let L : HirzCircleModel →L[ℝ] ℂ := mfderiv (𝓡 1) 𝓘(ℝ,ℂ) (fun g : Circle ↦ (g:ℂ)) 1
  have he : L (hirzCircleAngleD 1) = Complex.I := hirzCircleCoeD_angle
  rw [h,map_zero] at he
  exact Complex.I_ne_zero he.symm

theorem hirzCircleAngleD_smul (a : ℝ) : hirzCircleAngleD a = a • hirzCircleAngleD 1 := by
  have h := map_smul hirzCircleAngleD a (1:ℝ)
  rwa [smul_eq_mul,mul_one] at h

theorem hirzCircleAngleD_injective : Function.Injective hirzCircleAngleD := by
  intro a b h
  have hz : hirzCircleAngleD (a-b) = 0 := by
    rw [map_sub,h,sub_self]
  rw [hirzCircleAngleD_smul] at hz
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hirzCircleAngleD_one_ne)

theorem hirzCircleAngleD_surjective : Function.Surjective hirzCircleAngleD := by
  have hn : hirzCircleAngleD 1 (0 : Fin 1) ≠ 0 := by
    intro h
    apply hirzCircleAngleD_one_ne
    ext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    rw [hi]
    exact h
  intro u
  refine ⟨u 0 / hirzCircleAngleD 1 0,?_⟩
  rw [hirzCircleAngleD_smul]
  ext i
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  rw [hi]
  change u 0 / hirzCircleAngleD 1 0 * hirzCircleAngleD 1 0 = u 0
  exact div_mul_cancel₀ _ hn

def hirzCircleAngleEquiv : ℝ ≃L[ℝ] HirzCircleModel :=
  (LinearEquiv.ofBijective hirzCircleAngleD.toLinearMap
    ⟨hirzCircleAngleD_injective,hirzCircleAngleD_surjective⟩).toContinuousLinearEquiv

theorem hirzCircleAngleEquiv_apply (a : ℝ) :
    hirzCircleAngleEquiv a = hirzCircleAngleD a := rfl

end CannasHarness.Delzant.Ch29Hirzebruch
