import CannasHarness.Chapter19ActualHW14CoordinateEquation

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold BigOperators Matrix
open CannasHarness.Smooth CannasHarness.Smooth.Ch19HW14 CannasHarness.Smooth.Ch06RiemannianCoordinates

namespace CannasHarness.Audit.HW14_7
variable {E M : Type*} {n : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

omit [T2Space M] in
theorem literalQuadraticLagrangian
    (e : Module.Basis (Fin n) ℝ E) (G : SmoothRiemannianMetric E M) (p : M) (x v : E) :
    metricLagrangian (chartGram G p) x v =
      ∑ i : Fin n, ∑ j : Fin n, chartGram G p x (e i) (e j) * e.repr v i * e.repr v j :=
  metricLagrangian_eq_book_sum e (chartGram G p) x v

theorem literalEulerLagrangeEquivalence
    (e : Module.Basis (Fin n) ℝ E) (G : SmoothRiemannianMetric E M) (p : M)
    {q : ℝ → E} {t : ℝ} (hq : q t ∈ (extChartAt 𝓘(ℝ,E) p).target)
    (hD : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s) (hA : DifferentiableAt ℝ (deriv q) t) :
    actualMetricEulerLagrange (chartGram G p) q t ↔
      ∀ k : Fin n, deriv (deriv (actualChartCoordinate e q k)) t +
        ∑ i : Fin n, ∑ j : Fin n,
          ((1 / 2 : ℝ) * ∑ l : Fin n, ((metricCoeff e (chartGram G p) (q t))⁻¹) l k *
            (fderiv ℝ (fun y => metricCoeff e (chartGram G p) y l i) (q t) (e j) +
             fderiv ℝ (fun y => metricCoeff e (chartGram G p) y l j) (q t) (e i) -
             fderiv ℝ (fun y => metricCoeff e (chartGram G p) y i j) (q t) (e l))) *
          deriv (actualChartCoordinate e q i) t * deriv (actualChartCoordinate e q j) t = 0 := by
  simpa only [bookChristoffelSymbol] using
    homework14_actual_chart_EulerLagrange_iff_printed_CoordinateEquations e G p hq hD hA

omit [FiniteDimensional ℝ E] in
theorem literalTimeCoordinate (e : Module.Basis (Fin n) ℝ E) (q : ℝ → E) (k : Fin n) :
    actualChartCoordinate e q k = fun s => e.repr (q s) k := rfl

#print axioms literalQuadraticLagrangian
#print axioms literalEulerLagrangeEquivalence
end CannasHarness.Audit.HW14_7
