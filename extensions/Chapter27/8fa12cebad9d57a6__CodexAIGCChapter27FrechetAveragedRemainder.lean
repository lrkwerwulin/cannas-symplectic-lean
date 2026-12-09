import CannasHarness.CodexAIGCChapter27AveragedDiagonalTaylor
import CannasHarness.CodexAIGCChapter27NormalSegmentDerivatives

set_option autoImplicit false
set_option maxSynthPendingDepth 4
open Set MeasureTheory
namespace CannasHarness.Smooth.Ch27FrechetAveragedRemainder
open Ch27SymmetricDualForms Ch27AveragedNormalForm Ch27AveragedDiagonalTaylor
open Ch27NormalSegmentDerivatives

variable {E V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "SF" => (symmetricForms V : Type _)

/-- The segment hypotheses of the averaged Taylor formula can be obtained
from two actual Fréchet derivatives in the normal variable. -/
theorem frechet_diagonal_normalAverage_eq
    (f : E × V → ℝ) (P : V → V →L[ℝ] ℝ) (H : E × V → SF) (b : E) (z : V)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt (fun w ↦ f (b, w)) (P (t • z)) (t • z))
    (hP : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt P (H (b, t • z) : Form V) (t • z))
    (hcrit : P 0 = 0)
    (hi : IntervalIntegrable (fun t : ℝ ↦ (H (b, t • z) : Form V) z z) volume 0 1)
    (hw : IntervalIntegrable (fun t : ℝ ↦ (1 - t) • H (b, t • z)) volume 0 1) :
    (normalAverage H b z : Form V) z z = f (b, z) - f (b, 0) := by
  let p (t : ℝ) := P (t • z) z
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    normal_segment_derivatives (fun w ↦ f (b,w)) P z t (H (b,t • z) : Form V) (hf t ht) (hP t ht)
  have hp : p 0 = 0 := by simp [p, hcrit]
  have hpCont : ContinuousOn p (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact fun t ht ↦ (hd t ht).2.continuousAt.continuousWithinAt
  exact diagonal_normalAverage_eq f H b z p (fun t ht ↦ (hd t ht).1)
    (fun t ht ↦ (hd t ht).2) hp hpCont.intervalIntegrable hi hw

end CannasHarness.Smooth.Ch27FrechetAveragedRemainder
