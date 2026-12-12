import CannasHarness.Chapter11ViterboActualFlatGaugeHamiltonian

open Set Metric Module
open scoped RealInnerProductSpace NNReal ContDiff Manifold
open CannasHarness.Smooth
open Ch11ViterboActualSphereGauge Ch11ViterboActualHomogeneousGaugeGradient
open Ch11ViterboActualGaugeGradientLipschitz Ch11ViterboActualSmoothPlateauProfile
open Ch11ViterboActualFlatGaugeHamiltonian

theorem auditActualFlatGaugeWithHomogeneousLipschitzTail
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {n : ℕ} [Fact (finrank ℝ E=n+1)] (r : Metric.sphere (0:E) 1→ℝ)
    (hr : ∀p,0<r p) (hR : ContMDiff (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) (𝓘(ℝ,ℝ)) ∞ r)
    (a : ℝ) :
    let g := actualViterboSphereGauge r
    let q := actualViterboGaugeGradient r
    let H := actualViterboFlatGaugeHamiltonian r a
    let p := actualViterboFlatGaugeGradient r a
    HasFDerivAt g (0:E→L[ℝ]ℝ) 0 ∧ ContDiff ℝ 1 g ∧
    (∀ x,∀ b : ℝ,0<b→q (b•x)=b•q x) ∧ (∃ L : ℝ≥0,LipschitzWith L q) ∧
    IsCompact {x : E | g x≤2} ∧ ContDiff ℝ ∞ H ∧
    (∀ x,g x≤1→H x=0) ∧
    (∀ x,HasFDerivAt H (innerSL ℝ (p x)) x) ∧
    ContDiff ℝ ∞ p ∧ (∃ L : ℝ≥0,LipschitzWith L p) ∧
    (∃ B : ℝ,∀ x,‖p x-a•q x‖≤B) ∧
    (∀ x,2≤g x→p x=a•q x) := by
  exact ⟨actual_viterbo_gauge_has_zero_derivative_at_origin r hr hR,
    actual_viterbo_gauge_contDiff_one r hr hR,
    fun x b hb=>actual_viterbo_gauge_gradient_smul r hr hR b hb x,
    actual_viterbo_gauge_gradient_global_lipschitz r hr hR,
    actual_viterbo_gauge_two_sublevel_compact r hr hR,
    actual_viterbo_flat_gauge_hamiltonian_contDiff r hr hR a,
    fun _ hx=>actual_viterbo_flat_profile_zero a hx,
    actual_viterbo_flat_gauge_hamiltonian_hasFDerivAt r hr hR a,
    actual_viterbo_flat_gauge_gradient_good r hr hR a⟩

#print axioms auditActualFlatGaugeWithHomogeneousLipschitzTail
