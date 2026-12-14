import CannasHarness.Chapter20NativeFiberLegendre

/- Literal native tangent and cotangent extended-chart audits. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set Bundle
open scoped ContDiff Manifold

namespace CannasHarness.RAW.Chapter20NativeFiberLegendre

open CannasHarness.Chapter20NativeCotangentExtChartOverlap
open CannasHarness.Chapter20NativeFiberLegendre

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,(E →L[ℝ] ℝ))

theorem raw_original_native_fiber_covector_in_the_actual_chart
    (p : M) (F : TangentBundle IE M → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (extChartAt IT (zeroTan p)).source)
    (z : TangentBundle IE M) (hz : z.proj ∈ (chartAt E p).source) :
    let z' := extChartAt IT (zeroTan p) z
    extChartAt IC (zeroCot p) (nativeFiberDerivative F z) =
      (z'.1,fderiv ℝ (fun w : E => F ((extChartAt IT (zeroTan p)).symm (z'.1,w))) z'.2) :=
  actual_native_fiber_derivative_coordinate p F hf z hz

theorem raw_original_native_legendre_coordinate_smooth_on_actual_image
    (p : M) (F : TangentBundle IE M → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (extChartAt IT (zeroTan p)).source) :
    ContDiffOn ℝ ∞
      ((extChartAt IC (zeroCot (E := E) p) : NativeCot (E := E) (M := M) → _) ∘
        nativeFiberDerivative F ∘ (extChartAt IT (zeroTan p)).symm)
      ((chartAt E p).target ×ˢ (univ : Set E)) := by
  have h := actual_native_fiber_derivative_chart_smooth p F hf
  rw [tanExtChart_target] at h
  exact h

#print axioms raw_original_native_fiber_covector_in_the_actual_chart
#print axioms raw_original_native_legendre_coordinate_smooth_on_actual_image

end CannasHarness.RAW.Chapter20NativeFiberLegendre
