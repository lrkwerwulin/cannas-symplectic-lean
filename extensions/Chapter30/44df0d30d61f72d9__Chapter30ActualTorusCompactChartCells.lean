import CannasHarness.Chapter30ActualTorusAmbientInverseChart
import CannasHarness.Chapter30ActualFiniteDensityCover

/-! A compact actual regular level has a finite disjoint Borel
partition whose genuine original chart images have compact
carriers within the respective native chart targets. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Metric TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle

variable {K : Type*} [Fintype K] {Z : Type*} [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ K) Z]
local notation "EF" => EuclideanSpace ℝ K

private theorem actual_native_level_chart_precompact_owner (z : Z) :
    ∃ U : Opens Z,z∈U ∧ (U:Set Z)⊆(chartAt EF z).source ∧
      ∃ C : Set EF,IsCompact C ∧ C⊆(chartAt EF z).target ∧ (chartAt EF z) '' (U:Set Z)⊆C := by
  let e := chartAt EF z
  have hz : z∈e.source := mem_chart_source EF z
  obtain ⟨r,hr,hR⟩ := Metric.isOpen_iff.mp e.open_target (e z) (e.map_source hz)
  let U : Opens Z := ⟨e.source∩e ⁻¹' ball (e z) (r/2),e.isOpen_inter_preimage isOpen_ball⟩
  refine ⟨U,⟨hz,mem_ball_self (by positivity)⟩,inter_subset_left,closedBall (e z) (r/2),
    isCompact_closedBall ..,?_,?_⟩
  · exact (closedBall_subset_ball (by linarith : r/2<r)).trans hR
  · rintro _ ⟨u,hu,rfl⟩
    exact ball_subset_closedBall hu.2

variable [MeasurableSpace Z] [BorelSpace Z]

private theorem actual_native_level_cell_borel_chart (z : Z) (S : Set Z)
    (hS : MeasurableSet S) (hs : S⊆(chartAt EF z).source) :
    MeasurableSet ((chartAt EF z) '' S) := by
  let e := chartAt EF z
  let f : e.source→EF := fun z' => e z'
  have hf : MeasurableEmbedding f :=
    (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).comp e.toHomeomorphSourceTarget.measurableEmbedding
  have hG : f '' ((Subtype.val : e.source→Z) ⁻¹' S)=e '' S := by
    ext x
    constructor
    · rintro ⟨z',hz',rfl⟩
      exact ⟨z',hz',rfl⟩
    · rintro ⟨z',hz',rfl⟩
      exact ⟨⟨z',hs hz'⟩,hz',rfl⟩
  exact hG ▸ hf.measurableSet_image.mpr (measurable_subtype_coe hS)

variable [CompactSpace Z]

theorem actual_native_compact_torus_level_finite_chart_cells :
    ∃ (k : ℕ) (z : Fin k→Z) (S : Fin k→Set Z) (C : Fin k→Set EF),
      (⋃ j,S j=univ) ∧ Pairwise (Disjoint on S) ∧
      ∀ j,MeasurableSet (S j) ∧ S j⊆(chartAt EF (z j)).source ∧
        MeasurableSet ((chartAt EF (z j)) '' S j) ∧
        (chartAt EF (z j)) '' S j⊆C j ∧ IsCompact (C j) ∧ C j⊆(chartAt EF (z j)).target := by
  classical
  choose U hU hUs C hCC hCT hUC using (fun z : Z => actual_native_level_chart_precompact_owner (K:=K) z)
  obtain ⟨k,z,S,hS,hSM,hSD,hSC⟩ := actual_compact_cover_finite_borel_cells U hU
  refine ⟨k,z,S,C∘z,hSC,hSD,?_⟩
  intro j
  have hs := (hS j).trans (hUs (z j))
  exact ⟨hSM j,hs,actual_native_level_cell_borel_chart (z j) (S j) (hSM j) hs,
    (image_mono (hS j)).trans (hUC (z j)),hCC (z j),hCT (z j)⟩

#print axioms actual_native_compact_torus_level_finite_chart_cells
end CannasHarness.Smooth.Ch30BookCircle
