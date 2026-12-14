import CannasHarness.Chapter23ActualShortCircleOrbitDerivative

set_option autoImplicit false
set_option warningAsError true
open scoped Manifold ContDiff

namespace CannasHarness.Raw
open CannasHarness.Smooth.Chapter23CircleOrbitPeriod

theorem literal_short_radian_orbit_chart_derivative {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    [AddAction (AddCircle (2 * Real.pi)) M] [ContinuousVAdd (AddCircle (2 * Real.pi)) M]
    (hA : ContMDiff ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun z : ℝ × M => (z.1 : AddCircle (2 * Real.pi)) +ᵥ z.2))
    (x : M) [Finite (AddAction.stabilizer (AddCircle (2 * Real.pi)) x)] (t : ℝ) :
    let Q := AddCircle (2 * Real.pi /
      (Nat.card (AddAction.stabilizer (AddCircle (2 * Real.pi)) x) : ℝ))
    ∃ c : OpenPartialHomeomorph ℝ Q, t ∈ c.source ∧
      ∃ e : Q ≃ₜ AddAction.orbit (AddCircle (2 * Real.pi)) x,
        (∀ u : ℝ, (e (c u) : M) = (u : AddCircle (2 * Real.pi)) +ᵥ x) ∧
        ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ (fun u : ℝ => (e (c u) : M)) ∧
        let D := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun u : ℝ => (e (c u) : M)) t
        Function.Injective D ∧ D (1 : ℝ) ≠ 0 ∧
          LinearMap.range D.toLinearMap = Submodule.span ℝ {D (1 : ℝ)} := by
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  exact ⟨shortCircleOrbitTimeChart (2 * Real.pi) hp x t,
    shortCircleOrbitTimeChart_center_mem (2 * Real.pi) hp x t,
    actualShortOrbitHomeo (2 * Real.pi) hp x,
    fun u => actualShortOrbitHomeo_apply_mk (2 * Real.pi) hp x u,
    actual_short_circle_orbit_chart_derivative (2 * Real.pi) hp hA x t⟩

#print axioms literal_short_radian_orbit_chart_derivative
end CannasHarness.Raw
