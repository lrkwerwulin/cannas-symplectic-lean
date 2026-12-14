import CannasHarness.Chapter23ActualShortCircleOrbitSubtypeChart

set_option autoImplicit false
set_option warningAsError true
open Set Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Raw
open CannasHarness.Smooth.Chapter23CircleOrbitPeriod

theorem literal_actual_short_radian_orbit_subtype_coordinates {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddAction (AddCircle (2 * Real.pi)) M] [ContinuousVAdd (AddCircle (2 * Real.pi)) M]
    (hA : ContMDiff ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun z : ℝ × M => (z.1 : AddCircle (2 * Real.pi)) +ᵥ z.2))
    (x : M) [Finite (AddAction.stabilizer (AddCircle (2 * Real.pi)) x)] (t : ℝ) :
    let hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
    let O := AddAction.orbit (AddCircle (2 * Real.pi)) x
    let H := actualShortOrbitHomeo (2 * Real.pi) hp x
    let W := shortCircleOrbitTimeChart (2 * Real.pi) hp x t
    ∃ (L : E →L[ℝ] ℝ) (Q : OpenPartialHomeomorph M (ℝ × L.ker))
      (F : OpenPartialHomeomorph O ℝ) (N : OpenPartialHomeomorph ℝ ℝ) (T B : Set ℝ),
      IsOpen T ∧ IsOpen B ∧ t ∈ T ∧ 0 ∈ B ∧
      F.source = (Subtype.val : O → M) ⁻¹' Q.source ∧ F.target = B ∧
      H (W t) ∈ F.source ∧ F (H (W t)) = 0 ∧
      (∀ p : O, F p = (Q (p : M)).1) ∧
      (∀ b ∈ B, (F.symm b : M) = Q.symm (b, 0)) ∧
      T = W.source ∩ (H ∘ W) ⁻¹' F.source ∧
      MapsTo (H.symm ∘ F.symm) B W.target ∧
      EqOn (F ∘ H ∘ W) N T ∧ EqOn (W.symm ∘ H.symm ∘ F.symm) N.symm B ∧
      ContDiffOn ℝ ∞ (F ∘ H ∘ W) T ∧
      ContDiffOn ℝ ∞ (W.symm ∘ H.symm ∘ F.symm) B := by
  let hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  obtain ⟨G,V,hVo,F,hFs,hFt,hFc,hF0,hF,hFi,hT,hB,hforw,hback,hSc,hSi⟩ :=
    actual_shortOrbit_horizontal_subtypeChart (2 * Real.pi) hp hA x t
  let c := shortCircleOrbitInRealChart (2 * Real.pi) hp x t
  let Q := ((chartAt E (c t)).trans G.straightenChart).restrOpen V hVo
  exact ⟨G.readout,Q,F,G.parameter,G.timeWindow,G.baseWindow,
    G.time_open,G.base_open,G.time_center,G.base_center,
    hFs,hFt,hFc,hF0,hF,hFi,hT,hB,hforw,hback,hSc,hSi⟩

#print axioms literal_actual_short_radian_orbit_subtype_coordinates
end CannasHarness.Raw
