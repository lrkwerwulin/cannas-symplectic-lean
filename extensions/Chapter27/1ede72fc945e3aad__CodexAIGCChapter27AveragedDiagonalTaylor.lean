import CannasHarness.CodexAIGCChapter27AveragedFormEval
import CannasHarness.CodexAIGCChapter27AveragedNormalForm
import CannasHarness.CodexAIGCChapter27SegmentTaylor

set_option autoImplicit false
set_option maxSynthPendingDepth 4
open Set MeasureTheory
namespace CannasHarness.Smooth.Ch27AveragedDiagonalTaylor
open Ch27SymmetricDualForms Ch27AveragedNormalForm Ch27AveragedFormEval

variable {E V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "SF" => (symmetricForms V : Type _)

/-- The diagonal of the actual averaged form equals the true scalar Taylor
remainder when the displayed normal Hessian supplies the segment derivatives. -/
theorem diagonal_normalAverage_eq
    (f : E × V → ℝ) (H : E × V → SF) (b : E) (z : V) (p : ℝ → ℝ)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ f (b, s • z)) (p t) t)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt p ((H (b, t • z) : Form V) z z) t)
    (hp0 : p 0 = 0)
    (pi : IntervalIntegrable p volume 0 1)
    (hi : IntervalIntegrable (fun t : ℝ ↦ (H (b, t • z) : Form V) z z) volume 0 1)
    (hw : IntervalIntegrable (fun t : ℝ ↦ (1 - t) • H (b, t • z)) volume 0 1) :
    (normalAverage H b z : Form V) z z = f (b, z) - f (b, 0) := by
  have he := averaged_eval_eq (fun t : ℝ ↦ (1 - t) • H (b, t • z)) z hw
  have hT := Ch27SegmentTaylor.unitSegment_quadratic_remainder
    (fun t : ℝ ↦ f (b, t • z)) p (fun t : ℝ ↦ (H (b, t • z) : Form V) z z)
    hg hp hp0 pi hi
  change (normalAverage H b z : Form V) z z = _ at he
  rw [he]
  simpa only [Submodule.coe_smul, smul_apply, smul_eq_mul, one_smul, zero_smul]
    using hT

end CannasHarness.Smooth.Ch27AveragedDiagonalTaylor
