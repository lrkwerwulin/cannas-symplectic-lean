import CannasHarness.CodexAIGCChapter27CoordinateNormalDerivatives
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Group.Submodule

set_option autoImplicit false
set_option maxSynthPendingDepth 4
open scoped ContDiff
namespace CannasHarness.Smooth.Ch27CoordinateNormalHessian
open ContinuousLinearMap Ch27SymmetricDualForms Ch27CoordinateNormalDerivatives
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "SF" => (symmetricForms V : Type _)

/-- Restrict both slots of the original Hessian continuously, not just pointwise. -/
noncomputable def restrictNormal : Form (E × V) →L[ℝ] Form V :=
  (compL ℝ V (Dual (E × V)) (Dual V) (verticalDual (E := E) (V := V))).comp
    ((compL ℝ V (E × V) (Dual (E × V))).flip (inr ℝ E V))

theorem restrictNormal_eq (S : Form (E × V)) :
    restrictNormal S = normalBilinear S := rfl

theorem normalBilinear_symm {f : E × V → ℝ} {x : E × V}
    (h : ContDiffAt ℝ 2 f x) :
    normalBilinear (fderiv ℝ (fderiv ℝ f) x) ∈ symmetricForms V := by
  change (normalBilinear (fderiv ℝ (fderiv ℝ f) x)).flip =
    normalBilinear (fderiv ℝ (fderiv ℝ f) x)
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have hs : IsSymmSndFDerivAt ℝ f x := h.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField])
  change normalBilinear (fderiv ℝ (fderiv ℝ f) x) w v =
    normalBilinear (fderiv ℝ (fderiv ℝ f) x) v w
  rw [normalBilinear_apply, normalBilinear_apply]
  exact hs _ _

/-- On the smooth locus this is exactly the restricted Hessian as a symmetric form.
Only off that locus is it extended by zero. -/
noncomputable def normalHessian (f : E × V → ℝ) (x : E × V) : SF := by
  classical
  exact if h : ContDiffAt ℝ 2 f x then
    ⟨normalBilinear (fderiv ℝ (fderiv ℝ f) x), normalBilinear_symm h⟩ else 0

theorem coe_normalHessian {f : E × V → ℝ} {x : E × V}
    (h : ContDiffAt ℝ 2 f x) :
    (normalHessian f x : Form V) = normalBilinear (fderiv ℝ (fderiv ℝ f) x) := by
  classical
  simp only [normalHessian, dif_pos h]

end CannasHarness.Smooth.Ch27CoordinateNormalHessian
