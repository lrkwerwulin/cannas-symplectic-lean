import CannasHarness.CodexAIGCChapter27SymmetricDualForms
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 4
open MeasureTheory
namespace CannasHarness.Smooth.Ch27AveragedNormalForm
open Ch27SymmetricDualForms

variable {E V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "SF" => (symmetricForms V : Type _)

/-- The genuine interval integral in the complete space of symmetric forms. -/
noncomputable def normalAverage (H : E × V → SF) (b : E) (z : V) : SF :=
  ∫ t in (0 : ℝ)..1, (1 - t) • H (b, t • z)

theorem unit_weight_integral :
    (∫ t in (0 : ℝ)..1, 1 - t) = (2⁻¹ : ℝ) := by
  have h : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const h,
    intervalIntegral.integral_const, integral_id]
  norm_num

theorem normalAverage_at_zero (H : E × V → SF) (b : E) :
    normalAverage H b 0 = (2⁻¹ : ℝ) • H (b, 0) := by
  unfold normalAverage
  simp only [smul_zero]
  rw [intervalIntegral.integral_smul_const, unit_weight_integral]

end CannasHarness.Smooth.Ch27AveragedNormalForm
