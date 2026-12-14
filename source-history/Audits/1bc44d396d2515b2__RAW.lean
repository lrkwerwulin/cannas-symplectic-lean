import CannasHarness.Chapter23ActualShortCircleOrbitInducedInclusion

set_option autoImplicit false
set_option warningAsError true
open Set Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Raw
open CannasHarness.Smooth.Chapter23CircleOrbitPeriod

theorem literal_actual_short_radian_orbit_induced_inclusion {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddAction (AddCircle (2 * Real.pi)) M] [ContinuousVAdd (AddCircle (2 * Real.pi)) M]
    (hA : ContMDiff ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun z : ℝ × M => (z.1 : AddCircle (2 * Real.pi)) +ᵥ z.2))
    (x : M) [Finite (AddAction.stabilizer (AddCircle (2 * Real.pi)) x)] :
    let hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
    let O := AddAction.orbit (AddCircle (2 * Real.pi)) x
    letI := actualShortOrbitInducedChartedSpace (2 * Real.pi) hp hA x
    letI := actualShortOrbitChartedSpace (2 * Real.pi) hp x
    let H := actualShortOrbitHomeo (2 * Real.pi) hp x
    let F := actualShortOrbitAmbient (2 * Real.pi) hp x
    let i : O → M := Subtype.val
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ i ∧
    ∀ p : O,
      let q := H.symm p
      let t := extChartAt 𝓘(ℝ,ℝ) q q
      let R : ℝ → M := fun u => (u : AddCircle (2 * Real.pi)) +ᵥ x
      let v := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) R t (1 : ℝ)
      let D := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) i p
      let A := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) F q
      D = A.comp (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) H.symm p) ∧
      Injective D ∧ LinearMap.range D.toLinearMap = LinearMap.range A.toLinearMap ∧
      v ≠ 0 ∧ LinearMap.range D.toLinearMap = Submodule.span ℝ {v} := by
  let hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  letI := actualShortOrbitInducedChartedSpace (2 * Real.pi) hp hA x
  letI := actualShortOrbitChartedSpace (2 * Real.pi) hp x
  refine ⟨actualShortOrbit_induced_inclusion_contMDiff (2 * Real.pi) hp hA x,?_⟩
  intro p
  obtain ⟨hi,hR⟩ := actualShortOrbit_induced_inclusion_mfderiv_range (2 * Real.pi) hp hA x p
  have hLine := actualShortOrbit_induced_inclusion_mfderiv_line (2 * Real.pi) hp hA x p
  exact ⟨actualShortOrbit_induced_inclusion_mfderiv_factor (2 * Real.pi) hp hA x p,
    hi,hR,hLine.1,hLine.2⟩

#print axioms literal_actual_short_radian_orbit_induced_inclusion
end CannasHarness.Raw
