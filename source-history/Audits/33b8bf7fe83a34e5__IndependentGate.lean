import CannasHarness.Chapter27OriginalCircleCriticalLevelNeighborhood
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Filter Topology Metric
open scoped ContDiff Manifold
open CannasHarness.Smooth CannasHarness.Smooth.Ch27CriticalSlices
open CannasHarness.Smooth.Ch27MorseGenerator

namespace IndependentCriticalBoxGate

section Models
variable {F N P : Type*} [NormedAddCommGroup F] [NormedAddCommGroup N] [NormedAddCommGroup P]

theorem literal_open_box_is_metric_ball (r : ℝ) :
    ball (0 : F) r ×ˢ ball (0 : N) r ×ˢ ball (0 : P) r = ball (0 : F × N × P) r :=
  signedCriticalBox_eq_ball r

variable [NormedSpace ℝ F] [NormedSpace ℝ N] [NormedSpace ℝ P]

theorem true_critical_central_connected (r : ℝ) (hr : 0 < r) :
    IsPathConnected {z : F × N × P | z ∈ signedCriticalBox r ∧ ‖z.2.2‖^2=‖z.2.1‖^2} := by
  have he : {z : F × N × P | z ∈ signedCriticalBox r ∧ ‖z.2.2‖^2=‖z.2.1‖^2} =
      signedCriticalSlice r 0 := by
    ext z
    simp only [signedCriticalSlice,signedQuadraticValue,mem_setOf_eq,sub_eq_zero]
  rw [he]
  exact signedCriticalSlice_zero_isPathConnected r hr

omit [NormedSpace ℝ F] [NormedSpace ℝ N] in
theorem true_positive_radial_image (r h : ℝ) (hr : 0 < r) (hh : 0 < h) (hsmall : h < r^2) :
    signedCriticalSlice (F := F) (N := N) (P := P) r h =
      (fun z : F × N × P => (z.1,z.2.1,Real.sqrt (h+‖z.2.1‖^2) • z.2.2)) ''
        (ball 0 r ×ˢ ball 0 (Real.sqrt (r^2-h)) ×ˢ sphere 0 1) :=
  signedCriticalSlice_pos_eq_image r h hr hh hsmall

theorem true_negative_open_slice_connected (r h : ℝ) (hr : 0 < r) (hh : h < 0) (hs : -h<r^2)
    (hk : 1 < Module.rank ℝ N) :
    IsPathConnected (signedCriticalSlice (F := F) (N := N) (P := P) r h) :=
  signedCriticalSlice_neg_isPathConnected r h hr hh hs hk

omit [NormedSpace ℝ F] [NormedSpace ℝ N] in
theorem true_absent_positive_side (r h : ℝ) [FiniteDimensional ℝ P]
    (hh : 0 < h) (hP : Module.finrank ℝ P = 0) :
    signedCriticalSlice (F := F) (N := N) (P := P) r h = ∅ :=
  signedCriticalSlice_pos_empty_of_finrank_zero r h hh hP

theorem true_all_small_slices_and_exact_sides [FiniteDimensional ℝ N] [FiniteDimensional ℝ P]
    (r h : ℝ) (hr : 0 < r) (hh : |h| < r^2)
    (hN : Module.finrank ℝ N ≠ 1) (hP : Module.finrank ℝ P ≠ 1) :
    IsPreconnected (signedCriticalSlice (F := F) (N := N) (P := P) r h) ∧
      ((signedCriticalSlice (F := F) (N := N) (P := P) r h).Nonempty ↔
        h=0 ∨ (h<0 ∧ 0<Module.finrank ℝ N) ∨ (0<h ∧ 0<Module.finrank ℝ P)) := by
  obtain ⟨hc,he⟩ := signedCriticalSlice_actual_local_topology (F := F) r h hr hh hN hP
  refine ⟨?_,he⟩
  rcases hc with he' | hp
  · rw [he']; exact isPreconnected_empty
  · exact hp.isConnected.isPreconnected

end Models

section Original
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem actual_critical_original_small_open_fiber (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ) (hG : Module.finrank ℝ D=1)
    (X : D) (hX : X ≠ 0) (p : M) (hp : p ∈ momentCriticalSet (E := E) μ X)
    (A : Set M) (hA : IsOpen A) (hpA : p ∈ A) :
    ∃ W : Set M, IsOpen W ∧ p∈W ∧ W⊆A ∧
      IsPathConnected (W ∩ (fun x : M => μ x X) ⁻¹' {μ p X}) :=
  original_circle_critical_value_has_local_pathconnected_slice ψ w μ hμ hG X hX p hp A hA hpA

theorem actual_critical_original_open_box_all_nearby (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ) (hG : Module.finrank ℝ D=1)
    (X : D) (hX : X ≠ 0) (p : M) (hp : p ∈ momentCriticalSet (E := E) μ X) :
    ∃ n m : ℕ, n≠1 ∧ m≠1 ∧
      ∀ A : Set M, IsOpen A → p∈A →
      ∃ W : Set M, IsOpen W ∧ p∈W ∧ W⊆A ∧ ∃ δ>0, ∀ t : ℝ, |t-μ p X|<δ →
        IsPreconnected (W ∩ (fun x : M => μ x X) ⁻¹' {t}) ∧
        (((W ∩ (fun x : M => μ x X) ⁻¹' {t}).Nonempty) ↔
          t=μ p X ∨ (t<μ p X ∧ 0<n) ∨ (μ p X<t ∧ 0<m)) := by
  obtain ⟨n,m,hn,hm,H⟩ := exists_original_circle_critical_box_level_topology ψ w μ hμ hG X hX p hp
  refine ⟨n,m,hn,hm,?_⟩
  intro A hA hpA
  obtain ⟨W,hW,hWp,hWA,δ,hδ,h⟩ := H A hA hpA
  refine ⟨W,hW,hWp,hWA,δ,hδ,?_⟩
  intro t ht
  obtain ⟨hc,he⟩ := h t ht
  refine ⟨?_,he⟩
  rcases hc with hz | hp'
  · rw [hz]; exact isPreconnected_empty
  · exact hp'.isConnected.isPreconnected

end Original

#print axioms literal_open_box_is_metric_ball
#print axioms true_critical_central_connected
#print axioms true_positive_radial_image
#print axioms true_negative_open_slice_connected
#print axioms true_absent_positive_side
#print axioms true_all_small_slices_and_exact_sides
#print axioms actual_critical_original_small_open_fiber
#print axioms actual_critical_original_open_box_all_nearby
end IndependentCriticalBoxGate
