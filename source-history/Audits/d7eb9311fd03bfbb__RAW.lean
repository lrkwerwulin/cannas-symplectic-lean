import CannasHarness.Chapter23ActualShortCircleOrbitInducedCover

set_option autoImplicit false
set_option warningAsError true
open Set Function
open scoped ContDiff Manifold Topology
namespace CannasHarness.Raw
open CannasHarness.Smooth.Chapter23CircleOrbitPeriod

theorem literal_actual_short_radian_orbit_induced_open_atlas {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddAction (AddCircle (2 * Real.pi)) M] [ContinuousVAdd (AddCircle (2 * Real.pi)) M]
    (hA : ContMDiff ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun z : ℝ × M => (z.1 : AddCircle (2 * Real.pi)) +ᵥ z.2))
    (x : M) [Finite (AddAction.stabilizer (AddCircle (2 * Real.pi)) x)] :
    let hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
    let O := AddAction.orbit (AddCircle (2 * Real.pi)) x
    let H := actualShortOrbitHomeo (2 * Real.pi) hp x
    letI := actualShortOrbitInducedChartedSpace (2 * Real.pi) hp hA x
    ((⋃ t : ℝ, (actualShortOrbitInducedWindow (2 * Real.pi) hp hA x t).chart.source) =
      (univ : Set O)) ∧
    ∀ p : O,
      let t : ℝ := Quotient.out (H.symm p)
      let F := chartAt ℝ p
      (t : AddCircle (2 * Real.pi)) +ᵥ x = (p : M) ∧
      F = (actualShortOrbitInducedWindow (2 * Real.pi) hp hA x t).chart ∧
      p ∈ F.source ∧ IsOpen F.source ∧ F p = 0 ∧
      ∃ (L : E →L[ℝ] ℝ) (Q : OpenPartialHomeomorph M (ℝ × L.ker)),
        F.source = (Subtype.val : O → M) ⁻¹' Q.source ∧
        (∀ y : O, F y = (Q (y : M)).1) ∧
        (∀ b ∈ F.target, (F.symm b : M) = Q.symm (b,0)) := by
  let hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  letI := actualShortOrbitInducedChartedSpace (2 * Real.pi) hp hA x
  refine ⟨actualShortOrbitInduced_open_cover (2 * Real.pi) hp hA x, ?_⟩
  intro p
  exact ⟨actualShortOrbit_center_time_parent_action (2 * Real.pi) hp x p,
    rfl,mem_chart_source ℝ p,(chartAt ℝ p).open_source,
    actualShortOrbitInduced_chartAt_zero (2 * Real.pi) hp hA x p,
    actualShortOrbitInduced_chartAt_horizontal (2 * Real.pi) hp hA x p⟩

#print axioms literal_actual_short_radian_orbit_induced_open_atlas
end CannasHarness.Raw
