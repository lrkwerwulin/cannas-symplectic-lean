import CannasHarness.HW23NativeExteriorOneSmooth

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open ExteriorAlgebra Set
open scoped Manifold ContDiff
open CannasHarness.HW23

namespace CannasHarness.HW23.RawSmoothExterior
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IM" => 𝓘(ℝ,E)

theorem actual_global_ordinary_one_to_smooth_two
    (w : (p : M) → TangentSpace IM p →L[ℝ] ℝ)
    (hs : ContMDiff (IM).tangent 𝓘(ℝ,ℝ) ∞
      (fun v : TangentBundle IM M => w v.1 v.2)) :
    ∀ p : M, (fun q => dOneNativeAt M w q) ∈ germAlgebra IM M p ∧
      dOneNativeAt M w p ∈ ⋀[ℝ]^2 (Module.Dual ℝ (TangentSpace IM p)) :=
  fun p => ⟨dOneNativeSection_germ M w hs p, dOneNativeAt_degree M w p⟩

theorem actual_coordinate_diff_from_native_smooth
    (w : (p : M) → TangentSpace IM p →L[ℝ] ℝ)
    (hs : ContMDiff (IM).tangent 𝓘(ℝ,ℝ) ∞
      (fun v : TangentBundle IM M => w v.1 v.2)) (x : M) :
    ContDiffOn ℝ ∞
      (fun q : E => (w ((extChartAt IM x).symm q)).comp
        (show E →L[ℝ] TangentSpace IM ((extChartAt IM x).symm q) from
          mfderiv IM IM (extChartAt IM x).symm q))
      (extChartAt IM x).target :=
  chartCovector_smoothOn M w hs x

#print axioms actual_global_ordinary_one_to_smooth_two
#print axioms actual_coordinate_diff_from_native_smooth
end CannasHarness.HW23.RawSmoothExterior
