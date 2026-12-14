import CannasHarness.Chapter23ActualShortCircleOrbitInducedDiffeomorph

set_option autoImplicit false
set_option warningAsError true
open Set Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Raw
open CannasHarness.Smooth.Chapter23CircleOrbitPeriod

theorem literal_actual_short_radian_orbit_induced_diffeomorphism {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddAction (AddCircle (2 * Real.pi)) M] [ContinuousVAdd (AddCircle (2 * Real.pi)) M]
    (hA : ContMDiff ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun z : ℝ × M => (z.1 : AddCircle (2 * Real.pi)) +ᵥ z.2))
    (x : M) [Finite (AddAction.stabilizer (AddCircle (2 * Real.pi)) x)] :
    let hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
    let τ := (2 * Real.pi) / (Nat.card (AddAction.stabilizer (AddCircle (2 * Real.pi)) x) : ℝ)
    let O := AddAction.orbit (AddCircle (2 * Real.pi)) x
    letI := actualShortOrbitChartedSpace (2 * Real.pi) hp x
    letI := actualShortOrbitInducedChartedSpace (2 * Real.pi) hp hA x
    IsManifold 𝓘(ℝ,ℝ) ∞ (AddCircle τ) ∧ IsManifold 𝓘(ℝ,ℝ) ∞ O ∧
    ∃ D : AddCircle τ ≃ₘ⟮𝓘(ℝ,ℝ),𝓘(ℝ,ℝ)⟯ O,
      D.toHomeomorph = actualShortOrbitHomeo (2 * Real.pi) hp x ∧
      (∀ t : ℝ, (D (t : AddCircle τ) : M) = (t : AddCircle (2 * Real.pi)) +ᵥ x) ∧
      (∀ p : O, D.symm p = (actualShortOrbitHomeo (2 * Real.pi) hp x).symm p) := by
  let hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  letI := actualShortOrbitChartedSpace (2 * Real.pi) hp x
  letI := actualShortOrbitInducedChartedSpace (2 * Real.pi) hp hA x
  let D := actualShortOrbitInducedDiffeomorph (2 * Real.pi) hp hA x
  refine ⟨actualShortOrbit_atlas_isManifold (2 * Real.pi) hp x,
    actualShortOrbitInduced_isManifold (2 * Real.pi) hp hA x,D,
    actualShortOrbitInducedDiffeomorph_toHomeomorph (2 * Real.pi) hp hA x,?_,?_⟩
  · intro t
    exact actualShortOrbitHomeo_apply_mk (2 * Real.pi) hp x t
  · intro p
    rfl

#print axioms literal_actual_short_radian_orbit_induced_diffeomorphism
end CannasHarness.Raw
