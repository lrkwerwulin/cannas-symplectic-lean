import CannasHarness.Chapter24ActualCyclicConnectedWindowCounterexample

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff
open CannasHarness.Smooth.Ch24ActualCyclic

namespace CannasChapter24CyclicRaw
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem book_cyclic_partial_really_gives_local_factor
    (U : Set ((E × ℝ) × (E × ℝ))) (hU : IsOpen U)
    (H : (E × ℝ) × (E × ℝ) → ℝ) (hH : ContDiffOn ℝ ∞ H U)
    (hzero : ∀ z ∈ U, fderiv ℝ H z ((0,1),(0,0)) = 0)
    (z : (E × ℝ) × (E × ℝ)) (hz : z ∈ U) :
    ∃ ρ > 0, Metric.ball z ρ ⊆ U ∧
      let τ : (E × ℝ) × (E × ℝ) → (E × E) × ℝ := fun q => ((q.1.1,q.2.1),q.2.2)
      IsOpen (τ '' Metric.ball z ρ) ∧
      ∃ F : (E × E) × ℝ → ℝ,
        ContDiffOn ℝ ∞ F (τ '' Metric.ball z ρ) ∧
        ∀ w ∈ Metric.ball z ρ, H w = F ((w.1.1,w.2.1),w.2.2) :=
  cyclic_actual_smooth_factor_through_all_nearby_levels hU hH hzero z hz

theorem literal_global_claim_fails_even_on_connected_chart :
    ∃ (U : Set ((ℝ × ℝ) × (ℝ × ℝ))) (H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ),
      IsOpen U ∧ IsConnected U ∧ ContDiffOn ℝ ∞ H U ∧
      (∀ z ∈ U, fderiv ℝ H z ((0,1),(0,0)) = 0) ∧
      ¬ ∃ h : ℝ × ℝ → ℝ, ∀ (r : ℝ × ℝ) (a : ℝ), ((r.1,a),(r.2,0)) ∈ U →
        H ((r.1,a),(r.2,0)) = h r :=
  ⟨connectedSlitWindow,slitHamiltonian,connectedSlitWindow_open,connectedSlitWindow_connected,
    slitHamiltonian_smooth,slitHamiltonian_partial_zero,connectedSlitWindow_no_reduced_function_at_zero⟩

#print axioms book_cyclic_partial_really_gives_local_factor
#print axioms literal_global_claim_fails_even_on_connected_chart
end CannasChapter24CyclicRaw
