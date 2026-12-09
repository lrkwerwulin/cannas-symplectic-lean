import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.Bilinear

set_option autoImplicit false
namespace CannasHarness.Smooth.Ch27NormalSegmentDerivatives

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem line_hasDerivAt (z : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s • z) z t := by
  simpa only [one_smul, id_eq] using (hasDerivAt_id t).smul_const z

/-- The real-ray derivative and second derivative follow from the actual
Fréchet derivative and its derivative in the normal space. -/
theorem normal_segment_derivatives
    (f : V → ℝ) (P : V → V →L[ℝ] ℝ)
    (z : V) (t : ℝ) (H : V →L[ℝ] V →L[ℝ] ℝ)
    (hf : HasFDerivAt f (P (t • z)) (t • z))
    (hP : HasFDerivAt P H (t • z)) :
    HasDerivAt (fun s : ℝ ↦ f (s • z)) (P (t • z) z) t ∧
    HasDerivAt (fun s : ℝ ↦ P (s • z) z) (H z z) t := by
  let l := ContinuousLinearMap.apply ℝ ℝ z
  have h₁ := hf.comp_hasDerivAt t (line_hasDerivAt z t)
  have h₂ := (l.hasFDerivAt.comp (t • z) hP).comp_hasDerivAt t (line_hasDerivAt z t)
  exact ⟨h₁, h₂⟩

end CannasHarness.Smooth.Ch27NormalSegmentDerivatives
