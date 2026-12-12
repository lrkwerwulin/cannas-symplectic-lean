import Mathlib.Geometry.Manifold.Instances.Sphere

/-! Only the actual canonical Mathlib circle-model and smooth inclusion.
This isolated replay support supplies the two earlier interface names
used by the historical period-one chart, with the true installed atlas. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff
namespace CannasHarness.Smooth
abbrev NativeCircleLieModel := EuclideanSpace ℝ (Fin 1)

theorem nativeCircleCoe_contMDiff :
    ContMDiff 𝓘(ℝ, NativeCircleLieModel) 𝓘(ℝ, ℂ) ∞ (fun g : Circle => (g : ℂ)) := by
  letI : Fact (Module.finrank ℝ ℂ = 1+1) := finrank_real_complex_fact'
  exact contMDiff_coe_sphere (E := ℂ) (n := 1)
end CannasHarness.Smooth

#print axioms CannasHarness.Smooth.nativeCircleCoe_contMDiff
