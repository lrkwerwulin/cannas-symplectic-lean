import CannasHarness.Chapter06RiemannianActualOverlapFlow
import CannasHarness.Chapter06RiemannianNormalLengthComparison

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasRiemannianChartLengthRaw
open CannasHarness.Smooth CannasHarness.Smooth.Ch06RiemannianCoordinates
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

theorem raw_closed_interval_comparison (G : SmoothRiemannianMetric E M) (p : M) :
    ∃ A : ActualChartSprayGerm G p, ∀ q v : E, (q,v) ∈ A.unitDomain →
      ∀ w : ℝ → E, ContDiffOn ℝ 1 w (Icc 0 1) → w 0=0 → w 1=v →
        (∀ t ∈ Icc (0:ℝ) 1, (q,w t) ∈ A.unitDomain) →
        chartPathLength (chartGram G p) (fun t => (A.unitPhase (t,(q,v))).1) 0 1 ≤
          chartPathLength (chartGram G p) (fun t => (A.unitPhase (1,(q,w t))).1) 0 1 := by
  obtain ⟨A⟩ := exists_actualChartSprayGerm G p
  exact ⟨A,fun q v hz w hw h0 h1 hZ => A.radial_minimizes_among_chart_lifts
    (actual_chart_metric G p) q v hz w hw h0 h1 hZ⟩

theorem raw_actual_chart_ode (G : SmoothRiemannianMetric E M) (p q : M)
    {z : ℝ → E × E} {t : ℝ} (hz : (z t).1 ∈ actualOverlap (E := E) p q)
    (hZ : HasDerivAt z (spray (chartGram G p) (z t)) t) :
    let c : E × E → E × E := fun w =>
      (actualChange (E := E) p q w.1, fderiv ℝ (actualChange (E := E) p q) w.1 w.2)
    HasDerivAt (c ∘ z) (spray (chartGram G q) (c (z t))) t :=
  actualPhaseChange_solves G p q hz hZ

theorem raw_native_overlap (G : SmoothRiemannianMetric E M) (p q : M) :
    ∃ (A : ActualChartSprayGerm G p) (B : ActualChartSprayGerm G q),
      ∀ (y : E), y ∈ actualOverlap (E := E) p q → (y,0) ∈ A.unitDomain →
        (actualChange (E := E) p q y,0) ∈ B.unitDomain →
        ∃ W : Set (E × E), IsOpen W ∧ (y,0) ∈ W ∧
          W ⊆ A.unitDomain ∧ MapsTo (actualPhaseChange (E := E) p q) W B.unitDomain ∧
          ∀ z ∈ W, ∀ t ∈ Icc (0:ℝ) 1,
            (A.unitPhase (t,z)).1 ∈ actualOverlap (E := E) p q ∧
            actualPhaseChange (E := E) p q (A.unitPhase (t,z)) =
              B.unitPhase (t,actualPhaseChange (E := E) p q z) := by
  obtain ⟨A⟩ := exists_actualChartSprayGerm G p
  obtain ⟨B⟩ := exists_actualChartSprayGerm G q
  exact ⟨A,B,fun _ hy hA0 hB0 => actualOverlap_trajectories_agree G p q A B hy hA0 hB0⟩

#print axioms raw_closed_interval_comparison
#print axioms raw_actual_chart_ode
#print axioms raw_native_overlap
end CannasRiemannianChartLengthRaw
