import CannasHarness.Chapter27LiteralDisconnectedDimensionRefutation

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10500000

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27DisconnectedRefutation.Raw
open CannasHarness.Chapter29StandardCircleProductManifold
local instance : ChartedSpace Real₂ Torus₂ := standardCircleProductChartedSpace (Fin 2)

/-- Enter the true hypotheses on the actual positive-dimensional
native symplectic sum, not abstract supplied witnesses. -/
theorem raw_actual_two_plane_hamiltonian :
    IsManifold 𝓘(ℝ,ℂ) ∞ (ℂ ⊕ ℂ) ∧ T2Space (ℂ ⊕ ℂ) ∧
    separatePhaseAction.IsSymplectic planesSymplectic ∧
    IsMomentMap separatePhaseAction planesSymplectic separatePhaseMoment ∧
    (∀ g : Fin 2 → Circle, (∀ p : ℂ ⊕ ℂ, separatePhaseAction.action g p=p) → g=1) :=
  ⟨inferInstance, inferInstance, separatePhaseAction_symplectic,
    separatePhaseMoment_isMomentMap, separatePhaseAction_effective⟩

/-- Count actual real dimensions and keep disconnectedness explicit. -/
theorem raw_actual_dim_2_against_4 :
    Module.finrank ℝ ℂ=2 ∧ 2*Module.finrank ℝ Real₂=4 ∧ ¬ ConnectedSpace (ℂ ⊕ ℂ) := by
  refine ⟨Complex.finrank_real_complex, ?_, planes_not_connected⟩
  simp [Module.finrank_pi_fintype]

/-- Refute the literal implication after unfolding effectivity,
without importing or assuming the historical statement-only alias. -/
theorem raw_unrestricted_scope_is_false :
    ¬ (∀ (ψ : SmoothAction Real₂ (Fin 2 → Circle) ℂ (ℂ ⊕ ℂ))
      (w : SymplecticForm ℂ (ℂ ⊕ ℂ)) (μ : ℂ ⊕ ℂ → Real₂ →L[ℝ] ℝ),
      ψ.IsSymplectic w → IsMomentMap ψ w μ →
      (∀ g : Fin 2 → Circle, (∀ p : ℂ ⊕ ℂ, ψ.action g p=p) → g=1) →
      2*Module.finrank ℝ Real₂ ≤ Module.finrank ℝ ℂ) := by
  intro h
  exact separatePhase_not_printed_27_3 (h separatePhaseAction planesSymplectic separatePhaseMoment)

#print axioms raw_actual_two_plane_hamiltonian
#print axioms raw_actual_dim_2_against_4
#print axioms raw_unrestricted_scope_is_false
end CannasHarness.Smooth.Ch27DisconnectedRefutation.Raw
