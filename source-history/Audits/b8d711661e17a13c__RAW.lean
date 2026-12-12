import CannasHarness.Chapter27ActualHW21MovingHaarMetric

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Bundle MeasureTheory
open scoped ContDiff Manifold
namespace CannasActualHW21HaarMetricRaw
open CannasHarness.Smooth CannasHarness.Smooth.Ch27HW21InvariantMetric
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockAmbientHaarAverage
variable {E M K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [Fintype K]
local notation "Iᴹ" => 𝓘(ℝ,E)
local notation "Iᴿ" => 𝓘(ℝ,ℝ)
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel K
local notation "Iᵀ" => 𝓘(ℝ,D)
local notation "TB" => TangentBundle Iᴹ M
local instance stockAtlas : ChartedSpace D T := standardCircleProductChartedSpace K
local instance stockMeasure : MeasurableSpace T := borel T
local instance stockBorel : BorelSpace T := ⟨rfl⟩
local notation "μ" => actualStockAmbientProbabilityHaar K

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem original_moving_tangent_action (a : SmoothAction D T E M) :
    ContMDiff (((Iᴹ).tangent).prod Iᵀ) (Iᴹ).tangent ∞ (hw21TangentAction a) ∧
    ∀ (p : M) (u : E) (t : T),
      hw21TangentAction a ((⟨p,u⟩ : TB),t) =
        ⟨a.action t p,mfderiv Iᴹ Iᴹ (a.action t) p u⟩ :=
  ⟨hw21TangentAction_smooth a,fun p u t => hw21TangentAction_eq a ⟨p,u⟩ t⟩

theorem original_Haar_metric_bilinear_and_invariant
    (a : SmoothAction D T E M) (g₀ : SmoothRiemannianMetric E M)
    (p : M) (v w : E) (θ : T) :
    ((hw21HaarMetric a g₀).metric p).bilinear v w =
      (∫ g : T, ((g₀.metric (a.action g p)).bilinear
        (mfderiv Iᴹ Iᴹ (a.action g) p v) (mfderiv Iᴹ Iᴹ (a.action g) p w)) ∂μ) ∧
    ((hw21HaarMetric a g₀).metric (a.action θ p)).bilinear
      (mfderiv Iᴹ Iᴹ (a.action θ) p v) (mfderiv Iᴹ Iᴹ (a.action θ) p w) =
      ((hw21HaarMetric a g₀).metric p).bilinear v w ∧
    (v ≠ 0 → 0 < ((hw21HaarMetric a g₀).metric p).bilinear v v) :=
  ⟨hw21HaarMetric_eval a g₀ p v w,
   hw21HaarMetric_invariant a g₀ θ p v w,
   fun hv => ((hw21HaarMetric a g₀).metric p).positive v hv⟩

theorem original_Haar_average_smooth_on_the_entire_manifold
    (a : SmoothAction D T E M) (g₀ : SmoothRiemannianMetric E M) (X : SmoothVectorField E M) :
    ContMDiff Iᴹ Iᴿ ∞ (fun p : M => ∫ g : T, ((g₀.metric (a.action g p)).bilinear
      (mfderiv Iᴹ Iᴹ (a.action g) p (X.atPoint p))
      (mfderiv Iᴹ Iᴹ (a.action g) p (X.atPoint p))) ∂μ) := by
  exact (hw21HaarMetric a g₀).smooth X

#print axioms original_moving_tangent_action
#print axioms original_Haar_metric_bilinear_and_invariant
#print axioms original_Haar_average_smooth_on_the_entire_manifold
end CannasActualHW21HaarMetricRaw
