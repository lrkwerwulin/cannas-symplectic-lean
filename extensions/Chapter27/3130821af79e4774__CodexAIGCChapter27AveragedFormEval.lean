import CannasHarness.CodexAIGCChapter27SymmetricDualForms
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 4
open MeasureTheory
namespace CannasHarness.Smooth.Ch27AveragedFormEval
open Ch27SymmetricDualForms

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "SF" => (symmetricForms V : Type _)

/-- Bounded double evaluation, restricted to the actual symmetric submodule. -/
noncomputable def evalAt (z : V) : SF →L[ℝ] ℝ :=
  ((ContinuousLinearMap.apply ℝ ℝ z).comp
    (ContinuousLinearMap.apply ℝ (Dual V) z)).comp (symmetricForms V).subtypeL

theorem evalAt_norm_le (z : V) : ‖evalAt z‖ ≤ ‖z‖ ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
  intro S
  change ‖(S : Form V) z z‖ ≤ ‖z‖ ^ 2 * ‖(S : Form V)‖
  exact ((S : Form V).le_opNorm₂ z z).trans_eq (by ring)

theorem averaged_eval_eq (G : ℝ → SF) (z : V)
    (hG : IntervalIntegrable G volume 0 1) :
    (((∫ t in (0 : ℝ)..1, G t) : SF) : Form V) z z =
      ∫ t in (0 : ℝ)..1, (G t : Form V) z z := by
  exact ((evalAt z).intervalIntegral_comp_comm hG).symm

end CannasHarness.Smooth.Ch27AveragedFormEval
