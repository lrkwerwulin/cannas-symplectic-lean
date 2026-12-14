import CannasHarness.Chapter23ActualShortCircleOrbitInducedSmooth

set_option autoImplicit false
set_option warningAsError true
open Set Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Raw
open CannasHarness.Smooth.Chapter23CircleOrbitPeriod

theorem literal_actual_short_radian_orbit_induced_full_overlap {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddAction (AddCircle (2 * Real.pi)) M] [ContinuousVAdd (AddCircle (2 * Real.pi)) M]
    (hA : ContMDiff ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun z : ℝ × M => (z.1 : AddCircle (2 * Real.pi)) +ᵥ z.2))
    (x : M) [Finite (AddAction.stabilizer (AddCircle (2 * Real.pi)) x)] (t u : ℝ) :
    let hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
    let O := AddAction.orbit (AddCircle (2 * Real.pi)) x
    letI := actualShortOrbitInducedChartedSpace (2 * Real.pi) hp hA x
    let A := (actualShortOrbitInducedWindow (2 * Real.pi) hp hA x t).chart
    let B := (actualShortOrbitInducedWindow (2 * Real.pi) hp hA x u).chart
    let H := actualShortOrbitHomeo (2 * Real.pi) hp x
    let W := shortCircleOrbitTimeChart (2 * Real.pi) hp x t
    let Z := shortCircleOrbitTimeChart (2 * Real.pi) hp x u
    let F := W.symm ∘ H.symm ∘ A.symm
    let C := A.symm.trans B
    let D := A.target ∩ A.symm ⁻¹' B.source
    IsManifold 𝓘(ℝ,ℝ) ∞ O ∧
    A ∈ IsManifold.maximalAtlas 𝓘(ℝ,ℝ) ∞ O ∧ B ∈ IsManifold.maximalAtlas 𝓘(ℝ,ℝ) ∞ O ∧
    C.source = D ∧ IsOpen D ∧
    MapsTo F D (W.trans Z.symm).source ∧
    EqOn C (B ∘ H ∘ Z ∘ (W.trans Z.symm) ∘ F) D ∧
    ContDiffOn ℝ ∞ C D ∧ ContDiffOn ℝ ∞ C.symm C.target := by
  let hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  letI := actualShortOrbitInducedChartedSpace (2 * Real.pi) hp hA x
  let A := (actualShortOrbitInducedWindow (2 * Real.pi) hp hA x t).chart
  let B := (actualShortOrbitInducedWindow (2 * Real.pi) hp hA x u).chart
  let C := A.symm.trans B
  let D := A.target ∩ A.symm ⁻¹' B.source
  letI := actualShortOrbitInduced_isManifold (2 * Real.pi) hp hA x
  obtain ⟨hD,hMaps,_,hEq,hFor⟩ :=
    actualShortOrbitInduced_overlap (2 * Real.pi) hp hA x t u
  have hInv : ContDiffOn ℝ ∞ C.symm C.target := by
    change ContDiffOn ℝ ∞ (B.symm.trans A) (B.symm.trans A).source
    exact (actualShortOrbitInduced_overlap (2 * Real.pi) hp hA x u t).2.2.2.2
  have hOpen : IsOpen D := (show C.source = D from hD) ▸ C.open_source
  have ha : A ∈ atlas ℝ (actualPointOrbit (2 * Real.pi) x) := ⟨t,rfl⟩
  have hb : B ∈ atlas ℝ (actualPointOrbit (2 * Real.pi) x) := ⟨u,rfl⟩
  exact ⟨inferInstance,IsManifold.subset_maximalAtlas ha,IsManifold.subset_maximalAtlas hb,hD,hOpen,
    hD ▸ hMaps,hD ▸ hEq,hD ▸ hFor,hInv⟩

#print axioms literal_actual_short_radian_orbit_induced_full_overlap
end CannasHarness.Raw
