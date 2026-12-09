import CannasHarness.CodexAIGCChapter27SymmetricDualForms
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

set_option autoImplicit false
namespace CannasHarness.Smooth.Ch27CoordinateNormalDerivatives
open ContinuousLinearMap Ch27SymmetricDualForms
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Continuous restriction of a product covector to the actual vertical direction. -/
noncomputable def verticalDual : Dual (E × V) →L[ℝ] Dual V :=
  (compL ℝ V (E × V) ℝ).flip (inr ℝ E V)

noncomputable def normalDifferential (f : E × V → ℝ) (x : E × V) : Dual V :=
  verticalDual (fderiv ℝ f x)

noncomputable def normalBilinear (S : Form (E × V)) : Form V :=
  verticalDual.comp (S.comp (inr ℝ E V))

theorem normalBilinear_apply (S : Form (E × V)) (v w : V) :
    normalBilinear S v w = S (0,v) (0,w) := rfl

theorem coordinate_hasFDerivAt (f : E × V → ℝ) (b : E) (z : V)
    (hf : DifferentiableAt ℝ f (b,z)) :
    HasFDerivAt (fun w ↦ f (b,w)) (normalDifferential f (b,z)) z := by
  have h : HasFDerivAt (fun w : V ↦ (b,w)) (inr ℝ E V) z :=
    (hasFDerivAt_const b z).prodMk (hasFDerivAt_id z)
  exact hf.hasFDerivAt.comp z h

theorem coordinate_normalDifferential_hasFDerivAt (f : E × V → ℝ) (b : E) (z : V)
    (hf : DifferentiableAt ℝ (fderiv ℝ f) (b,z)) :
    HasFDerivAt (fun w ↦ normalDifferential f (b,w))
      (normalBilinear (fderiv ℝ (fderiv ℝ f) (b,z))) z := by
  have h : HasFDerivAt (fun w : V ↦ (b,w)) (inr ℝ E V) z :=
    (hasFDerivAt_const b z).prodMk (hasFDerivAt_id z)
  exact (verticalDual (E := E) (V := V)).hasFDerivAt.comp z (hf.hasFDerivAt.comp z h)

end CannasHarness.Smooth.Ch27CoordinateNormalDerivatives
