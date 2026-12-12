import CannasHarness.Chapter06RiemannianActualChartMetric

/-! Actual Euler–Lagrange equations for the quadratic metric action.
Both partial differentials and the time derivative of the velocity
covector are taken of the original native functions. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch19HW14

open Ch06RiemannianCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def metricLagrangian (g : E → Gram E) (x v : E) : ℝ := g x v v
def metricPositionDerivative (g : E → Gram E) (x v : E) : Covector E :=
  fderiv ℝ (fun y => metricLagrangian g y v) x
def metricVelocityDerivative (g : E → Gram E) (x v : E) : Covector E :=
  fderiv ℝ (metricLagrangian g x) v

theorem metricPositionDerivative_apply {g : E → Gram E} {x : E}
    (hg : DifferentiableAt ℝ g x) (v w : E) :
    metricPositionDerivative g x v w = fderiv ℝ g x w v v := by
  have hC := hasFDerivAt_const (𝕜 := ℝ) v x
  have h := ((hg.hasFDerivAt.clm_apply hC).clm_apply hC).fderiv
  have hh := congrArg (fun L : E →L[ℝ] ℝ => L w) h
  simpa [metricPositionDerivative,metricLagrangian] using hh

theorem metricVelocityDerivative_eq {g : E → Gram E} {x : E}
    (h : ∀ v w : E, g x v w = g x w v) (v : E) :
    metricVelocityDerivative g x v = (2:ℝ) • g x v := by
  have hD := ((g x).hasFDerivAt.clm_apply (hasFDerivAt_id v)).fderiv
  change fderiv ℝ (fun z : E => g x z z) v = _
  simp only [id_eq] at hD
  rw [hD]
  ext w
  change g x v w + g x w v = (2:ℝ)*g x v w
  rw [h w v]
  ring

theorem metricVelocityDerivative_actual_time {U : Set E} {g : E → Gram E}
    (hg : IsSmoothChartMetric U g) {q : ℝ → E} {t : ℝ}
    (hx : q t ∈ U) (hD : DifferentiableAt ℝ q t) (hA : DifferentiableAt ℝ (deriv q) t) :
    deriv (fun z => metricVelocityDerivative g (q z) (deriv q z)) t =
      (2:ℝ) • (fderiv ℝ g (q t) (deriv q t) (deriv q t) + g (q t) (deriv (deriv q) t)) := by
  have hd := (hg.smooth.contDiffAt (hg.open_target.mem_nhds hx)).differentiableAt
    (show (∞ : ℕ∞ω) ≠ 0 by simp)
  have hc : HasDerivAt (fun z : ℝ => g (q z)) (fderiv ℝ g (q t) (deriv q t)) t :=
    HasFDerivAt.comp_hasDerivAt t hd.hasFDerivAt hD.hasDerivAt
  have h := (hc.clm_apply hA.hasDerivAt).const_smul (2:ℝ)
  apply HasDerivAt.deriv
  apply h.congr_of_eventuallyEq
  have hn : q ⁻¹' U ∈ 𝓝 t := hD.continuousAt (hg.open_target.mem_nhds hx)
  filter_upwards [hn] with z hz
  exact metricVelocityDerivative_eq (hg.symmetric (q z) hz) (deriv q z)

def actualMetricEulerLagrange (g : E → Gram E) (q : ℝ → E) (t : ℝ) : Prop :=
  deriv (fun s => metricVelocityDerivative g (q s) (deriv q s)) t =
    metricPositionDerivative g (q t) (deriv q t)

private theorem metric_contraction_cancel {U : Set E} {g : E → Gram E}
    (h : IsSmoothChartMetric U g) {x : E} (hx : x ∈ U) (v : E)
    (hv : ∀ w, g x v w = 0) : v = 0 := by
  by_contra hne
  exact (h.positive x hx v hne).ne' (hv v)

variable [FiniteDimensional ℝ E]

theorem homework14_metric_EulerLagrange_iff_native_geodesic
    {U : Set E} {g : E → Gram E} (hg : IsSmoothChartMetric U g) {q : ℝ → E} {t : ℝ}
    (hx : q t ∈ U) (hD : DifferentiableAt ℝ q t) (hA : DifferentiableAt ℝ (deriv q) t) :
    actualMetricEulerLagrange g q t ↔
      deriv (deriv q) t + christoffel g (q t) (deriv q t) (deriv q t) = 0 := by
  let v := deriv q t
  let a := deriv (deriv q) t
  let K := christoffel g (q t) v v
  have hG := (hg.smooth.contDiffAt (hg.open_target.mem_nhds hx)).differentiableAt
    (show (∞ : ℕ∞ω) ≠ 0 by simp)
  have hK (w : E) : g (q t) K w =
      (1/2:ℝ) * (fderiv ℝ g (q t) v v w + fderiv ℝ g (q t) v v w - fderiv ℝ g (q t) w v v) :=
    christoffel_koszul hg hx v v w
  unfold actualMetricEulerLagrange
  rw [metricVelocityDerivative_actual_time hg hx hD hA]
  constructor
  · intro hel
    apply metric_contraction_cancel hg hx
    intro w
    have heq := congrArg (fun L : Covector E => L w) hel
    rw [metricPositionDerivative_apply hG] at heq
    change 2 * (fderiv ℝ g (q t) v v w + g (q t) a w) =
      fderiv ℝ g (q t) w v v at heq
    change g (q t) (a+K) w = 0
    rw [map_add, add_apply, hK w]
    linarith
  · intro h
    ext w
    rw [metricPositionDerivative_apply hG]
    have h0 := congrArg (fun z : E => g (q t) z w) h
    simp only [map_zero,zero_apply] at h0
    change g (q t) (a+K) w = 0 at h0
    rw [map_add, add_apply,hK w] at h0
    change 2 * (fderiv ℝ g (q t) v v w + g (q t) a w) =
      fderiv ℝ g (q t) w v v
    linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

theorem homework14_actual_chart_metric_EulerLagrange_iff_native_geodesic
    (G : SmoothRiemannianMetric E M) (p : M) {q : ℝ → E} {t : ℝ}
    (hq : q t ∈ (extChartAt 𝓘(ℝ,E) p).target)
    (hD : DifferentiableAt ℝ q t) (hA : DifferentiableAt ℝ (deriv q) t) :
    actualMetricEulerLagrange (chartGram G p) q t ↔
      deriv (deriv q) t + christoffel (chartGram G p) (q t) (deriv q t) (deriv q t) = 0 :=
  homework14_metric_EulerLagrange_iff_native_geodesic (actual_chart_metric G p) hq hD hA

#print axioms metricPositionDerivative_apply
#print axioms metricVelocityDerivative_eq
#print axioms metricVelocityDerivative_actual_time
#print axioms homework14_metric_EulerLagrange_iff_native_geodesic
#print axioms homework14_actual_chart_metric_EulerLagrange_iff_native_geodesic

end CannasHarness.Smooth.Ch19HW14
