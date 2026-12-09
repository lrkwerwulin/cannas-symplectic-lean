import CannasHarness.CodexAIGCChapter27ChartDerivative

set_option autoImplicit false
namespace CannasHarness.Smooth.Ch27ChartDerivativeEquivalence
open Ch27ChartDerivative
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The inverse-chart derivative as an actual continuous linear equivalence. -/
noncomputable def inverseChartDerivative (e : OpenPartialHomeomorph X Y) {x : X}
    (hx : x ∈ e.source) (he : DifferentiableAt ℝ e x)
    (hi : DifferentiableAt ℝ e.symm (e x)) : Y ≃L[ℝ] X where
  toFun := fderiv ℝ e.symm (e x)
  invFun := fderiv ℝ e x
  left_inv y := congrArg (fun A : Y →L[ℝ] Y ↦ A y) (fderiv_chart_left_right e hx he hi).2
  right_inv z := congrArg (fun A : X →L[ℝ] X ↦ A z) (fderiv_chart_left_right e hx he hi).1
  map_add' := (fderiv ℝ e.symm (e x)).map_add
  map_smul' := (fderiv ℝ e.symm (e x)).map_smul
  continuous_toFun := (fderiv ℝ e.symm (e x)).continuous
  continuous_invFun := (fderiv ℝ e x).continuous

theorem inverseChartDerivative_apply (e : OpenPartialHomeomorph X Y) {x : X}
    (hx : x ∈ e.source) (he : DifferentiableAt ℝ e x)
    (hi : DifferentiableAt ℝ e.symm (e x)) (v : Y) :
    inverseChartDerivative e hx he hi v = fderiv ℝ e.symm (e x) v := rfl

end CannasHarness.Smooth.Ch27ChartDerivativeEquivalence
