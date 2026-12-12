import CannasHarness.Chapter06RiemannianCompactNearest

/-! A local condition valid around each point of a compact diagonal
holds for every pair within a single positive original Riemannian
distance from one another, with first member in the compact set. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

theorem compact_diagonal_edist_radius {M : Type*} [PseudoEMetricSpace M] {K : Set M}
    (hK : IsCompact K) {O : Set (M × M)} (hO : IsOpen O)
    (hDiag : ∀ x ∈ K, (x,x) ∈ O) :
    ∃ r : ℝ≥0∞, 0 < r ∧ r < (⊤ : ℝ≥0∞) ∧ ∀ (x : M), x ∈ K →
      ∀ y : M, edist x y < r → (x,y) ∈ O := by
  classical
  have hW (p : K) : ∃ W : Set M, IsOpen W ∧ p.val ∈ W ∧ W ×ˢ W ⊆ O := by
    have hSS : ({p.val} : Set M) ×ˢ ({p.val} : Set M) ⊆ O := by
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      have ex : x = p.val := hx
      have ey : y = p.val := hy
      rw [ex,ey]
      exact hDiag p.val p.prop
    obtain ⟨U,V,hU,hV,hpU,hpV,hUV⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_singleton hO hSS
    exact ⟨U ∩ V,hU.inter hV,⟨hpU rfl,hpV rfl⟩,fun _ hz => hUV ⟨hz.1.1,hz.2.2⟩⟩
  choose W hWo hWp hWW using hW
  have hCover : K ⊆ ⋃ x : K, W x := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hWp ⟨x,hx⟩⟩
  obtain ⟨r,hr,hrCover⟩ := lebesgue_number_lemma_of_emetric hK hWo hCover
  let s := min r 1
  refine ⟨s,lt_min hr (by simp), (min_le_right r 1).trans_lt (by simp),?_⟩
  intro x hx y hy
  obtain ⟨p,hp⟩ := hrCover x hx
  have hxB : x ∈ Metric.eball x r := Metric.mem_eball_self hr
  have hyB : y ∈ Metric.eball x r := by
    change edist y x < r
    rw [edist_comm]
    exact hy.trans_le (min_le_left r 1)
  exact hWW p ⟨hp hxB,hp hyB⟩

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

theorem original_compact_diagonal_radius (G : SmoothRiemannianMetric E M) {K : Set M}
    (hK : IsCompact K) {O : Set (M × M)} (hO : IsOpen O)
    (hDiag : ∀ x ∈ K, (x,x) ∈ O) :
    ∃ r : ℝ≥0∞, 0 < r ∧ r < (⊤ : ℝ≥0∞) ∧ ∀ (x : M), x ∈ K →
      ∀ y : M, originalPiecewiseEDist G x y < r → (x,y) ∈ O := by
  letI : PseudoEMetricSpace M := originalRiemannianPseudoEMetric G
  exact compact_diagonal_edist_radius hK hO hDiag

#print axioms compact_diagonal_edist_radius
#print axioms original_compact_diagonal_radius
end CannasHarness.Smooth.Ch06RiemannianCoordinates
