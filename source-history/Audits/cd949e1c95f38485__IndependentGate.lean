import CannasHarness.Chapter23OriginalFreeLocus
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
namespace CannasHarness.Ch23BallRaw
open Smooth Smooth.Ch23FreeBallSlice
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "k" => Module.finrank ℝ E - Module.finrank ℝ D
local notation "H" => EuclideanSpace ℝ (Fin k)

theorem raw01_LITERAL_original23_5 (ψ : SmoothAction D G E M) : freeSliceStatement ψ := freeSlice ψ

omit [T2Space G] in
theorem raw02_ALL_small_radii_and_EXACT_dimension (ψ : SmoothAction D G E M) (p : M)
    (hf : ψ.stabilizer p = ⊥) :
    ∃ δ > 0, k + Module.finrank ℝ D = Module.finrank ℝ E ∧
      ∀ ε, 0 < ε → ε ≤ δ → Nonempty (SliceChart ψ p k ε) :=
  freeSlice_all_small_radii ψ p hf

theorem raw03_LITERAL_original23_6 (ψ : SmoothAction D G E M) : freeInvariantNeighborhoodStatement ψ :=
  freeInvariantNeighborhood ψ

theorem raw04_LITERAL_original23_7 (ψ : SmoothAction D G E M) : freeLocusOpenStatement ψ :=
  freeLocusOpen ψ

theorem raw05_ACTUAL_full_orbit_same_invariant_free_neighborhood
    (ψ : SmoothAction D G E M) (p : M) (hf : ψ.stabilizer p = ⊥) :
    ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ∃ s : SliceChart ψ p n ε,
      (∀ g, ψ.action g p ∈ s.chart.target) ∧
      (∀ g q, q ∈ s.chart.target → ψ.action g q ∈ s.chart.target) ∧
      (∀ q ∈ s.chart.target, ψ.stabilizer q = ⊥) := by
  obtain ⟨n,ε,hε,_hdim,⟨s⟩⟩ := freeSlice ψ p hf
  exact ⟨n,ε,hε,s,ballSlice_target_contains_orbit ψ p s hε,
    ballSlice_target_invariant ψ p s,ballSlice_target_free ψ p s⟩

omit [T2Space G] in
theorem raw06_LITERAL_ball_source_and_actual_action
    (ψ : SmoothAction D G E M) (p : M) (hf : ψ.stabilizer p = ⊥) :
    ∃ ε > 0, ∃ s : SliceChart ψ p k ε,
      s.chart.source = univ ×ˢ Metric.ball (0 : H) ε ∧
      ∀ g u, u ∈ Metric.ball (0 : H) ε → s.chart (g,u) = ψ.action g (s.chart (1,u)) := by
  obtain ⟨δ,hδ,_hdim,hs⟩ := freeSlice_all_small_radii ψ p hf
  obtain ⟨s⟩ := hs δ hδ le_rfl
  exact ⟨δ,hδ,s,s.source_eq,s.action_formula⟩

omit [T2Space G] in
theorem raw07_NATIVE_smooth_both_directions
    (ψ : SmoothAction D G E M) (p : M) (hf : ψ.stabilizer p = ⊥) :
    ∃ ε > 0, ∃ s : SliceChart ψ p k ε,
      ContMDiffOn (𝓘(ℝ,D).prod 𝓘(ℝ,H)) 𝓘(ℝ,E) ∞ s.chart s.chart.source ∧
      ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,D).prod 𝓘(ℝ,H)) ∞ s.chart.symm s.chart.target := by
  obtain ⟨δ,hδ,_hdim,hs⟩ := freeSlice_all_small_radii ψ p hf
  obtain ⟨s⟩ := hs δ hδ le_rfl
  exact ⟨δ,hδ,s,s.smooth,s.smooth_inverse⟩

omit [T2Space G] in
theorem raw08_ORIGINAL_actual_slice_inverse_coordinates
    (ψ : SmoothAction D G E M) (p : M) (hf : ψ.stabilizer p = ⊥) :
    ∃ ε > 0, ∃ s : SliceChart ψ p k ε,
      ∀ u ∈ Metric.ball (0 : H) ε, s.chart.symm (s.chart (1,u)) = (1,u) := by
  obtain ⟨δ,hδ,_hdim,hs⟩ := freeSlice_all_small_radii ψ p hf
  obtain ⟨s⟩ := hs δ hδ le_rfl
  exact ⟨δ,hδ,s,ballSlice_native_coordinates ψ p s⟩

omit [T2Space G] in
theorem raw09_ACTUAL_slice_parameter_injective
    (ψ : SmoothAction D G E M) (p : M) (hf : ψ.stabilizer p = ⊥) :
    ∃ ε > 0, ∃ s : SliceChart ψ p k ε,
      InjOn (fun u : H => s.chart (1,u)) (Metric.ball 0 ε) := by
  obtain ⟨δ,hδ,_hdim,hs⟩ := freeSlice_all_small_radii ψ p hf
  obtain ⟨s⟩ := hs δ hδ le_rfl
  exact ⟨δ,hδ,s,ballSlice_parameter_injective ψ p s⟩

theorem raw10_unfolded_original_free_locus_neighborhood
    (ψ : SmoothAction D G E M) (p : M) (hf : ψ.stabilizer p = ⊥) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      (∀ q ∈ U, ψ.stabilizer q = ⊥) ∧ ∀ g q, q ∈ U → ψ.action g q ∈ U :=
  freeInvariantNeighborhood ψ p hf

#print axioms raw01_LITERAL_original23_5
#print axioms raw02_ALL_small_radii_and_EXACT_dimension
#print axioms raw03_LITERAL_original23_6
#print axioms raw04_LITERAL_original23_7
#print axioms raw05_ACTUAL_full_orbit_same_invariant_free_neighborhood
#print axioms raw06_LITERAL_ball_source_and_actual_action
#print axioms raw07_NATIVE_smooth_both_directions
#print axioms raw08_ORIGINAL_actual_slice_inverse_coordinates
#print axioms raw09_ACTUAL_slice_parameter_injective
#print axioms raw10_unfolded_original_free_locus_neighborhood
end CannasHarness.Ch23BallRaw
