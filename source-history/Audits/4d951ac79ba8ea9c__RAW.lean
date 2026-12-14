import CannasHarness.Chapter25NativeActualTangentChartOverlap
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3100000
noncomputable section
open Bundle
open scoped Manifold
namespace CannasHarness.Smooth.Ch25NativeDirectSum
variable {E M W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "IM" => 𝓘(ℝ,E)
local notation "Tan" => TangentSpace IM
theorem raw_ch25_actual_stock_tangent_overlap_transports_all_real_components {x y z : M}
    (hx : z ∈ (chartAt E x).source) (hy : z ∈ (chartAt E y).source)
    (P : Tan z →L[ℝ] Tan z) (hP : P.comp P = P) (a : Tan z [⋀^Fin 2]→L[ℝ] W) :
    (nativeInChartProjection x z P).comp (nativeInChartProjection x z P) =
      nativeInChartProjection x z P ∧
    (nativeInChartProjection y z P).comp (nativeInChartProjection y z P) =
      nativeInChartProjection y z P ∧
    ((trivializationAt E Tan y).continuousLinearMapAt ℝ z).comp
      ((trivializationAt E Tan x).symmL ℝ z) = tangentCoordChange IM x y z ∧
    (let T := tangentCoordChange IM x y z
     let P₀ := nativeInChartProjection x z P
     let P₁ := nativeInChartProjection y z P
     let a₀ := a.compContinuousLinearMap ((trivializationAt E Tan x).symmL ℝ z)
     let a₁ := a.compContinuousLinearMap ((trivializationAt E Tan y).symmL ℝ z)
     vertTwoProjection P₀ a₀ = (vertTwoProjection P₁ a₁).compContinuousLinearMap T ∧
       mixedTwoProjection P₀ a₀ = (mixedTwoProjection P₁ a₁).compContinuousLinearMap T ∧
       horizTwoProjection P₀ a₀ = (horizTwoProjection P₁ a₁).compContinuousLinearMap T) :=
  ⟨native_inChart_projection_idempotent hx P hP,native_inChart_projection_idempotent hy P hP,
    native_tangent_transition_derivative hx hy,native_inChart_components_actual_overlap hx hy P a⟩
#print axioms raw_ch25_actual_stock_tangent_overlap_transports_all_real_components
end CannasHarness.Smooth.Ch25NativeDirectSum
