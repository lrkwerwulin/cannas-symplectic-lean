import CannasHarness.Chapter18NativeCoordinateField
import CannasHarness.Chapter18PlateauChartExtension

/-! An actual globally smooth Euclidean model field which agrees with
the original native field on a full open chart neighborhood. This
closes the two chart-calculus/localization prerequisites of the
native local ODE construction, without asserting that construction. -/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch18NativeChartODEModel

open Ch18NativeCoordinateField Ch18PlateauChartExtension

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- No coordinate-smoothness or global-extension provider is supplied:
both are proved for the actual original native field and chart. -/
theorem exists_globalModel_for_nativeField (X : SmoothVectorField E M) (p : M) :
    ∃ N K : Set E, IsOpen N ∧ chartAt E p p ∈ N ∧ N ⊆ (chartAt E p).target ∧
      IsCompact K ∧ K ⊆ (chartAt E p).target ∧ ∃ Z : E → E,
      ContDiff ℝ ∞ Z ∧
      (∀ y ∈ N, Z y = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p)
        ((chartAt E p).symm y) (X.atPoint ((chartAt E p).symm y))) ∧
      ∀ y ∉ K, Z y = 0 :=
  exists_globalSmooth_eqOn_neighborhood (chartAt E p).open_target
    ((chartAt E p).map_source (mem_chart_source E p))
    (coordField X p) (coordField_contDiffOn X p)

end CannasHarness.Smooth.Ch18NativeChartODEModel
