import CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold

namespace CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts

/-- The actual charts on the Euclidean sphere, with no new topology
and no charts imported from the previously constructed projective line. -/
@[implicit_reducible]
def bookRoundSphereChartedSpace : ChartedSpace ℂ BookRoundSphere := by
  classical
  refine {
    atlas := {e | e = bookNorthSphereChart ∨ e = bookSouthSphereChart}
    chartAt := fun p => if p ∈ bookNorthSphereChart.source then bookNorthSphereChart else bookSouthSphereChart
    mem_chart_source := ?_
    chart_mem_atlas := ?_
  }
  · intro p
    split_ifs with hp
    · exact hp
    · exact (bookSphere_oppositeCharts_cover p).resolve_left hp
  · intro p
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

section Smooth

variable (𝕜 : Type) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]

private theorem chartSelf_smooth (e : OpenPartialHomeomorph BookRoundSphere ℂ) :
    ContDiffOn 𝕜 ∞ (e.symm.trans e) (e.symm.trans e).source := by
  apply contDiff_id.contDiffOn.congr
  intro z hz
  have ht : z ∈ e.target := by
    rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hz
    exact hz.1
  exact e.right_inv ht

private theorem northToSouth_smooth :
    ContDiffOn 𝕜 ∞ (bookNorthSphereChart.symm.trans bookSouthSphereChart)
      (bookNorthSphereChart.symm.trans bookSouthSphereChart).source := by
  rw [bookSphereNorthToSouth_source]
  exact (contDiffOn_inv (𝕜 := 𝕜) (𝕜' := ℂ) (n := ∞)).congr
    (fun z hz => bookSphereNorthToSouth_inv z hz)

private theorem southToNorth_smooth :
    ContDiffOn 𝕜 ∞ (bookSouthSphereChart.symm.trans bookNorthSphereChart)
      (bookSouthSphereChart.symm.trans bookNorthSphereChart).source := by
  rw [bookSphereSouthToNorth_source]
  exact (contDiffOn_inv (𝕜 := 𝕜) (𝕜' := ℂ) (n := ∞)).congr
    (fun z hz => bookSphereSouthToNorth_inv z hz)

/-- Native smooth compatibility of the exact two actual chart maps,
in particular over both the real and complex scalars. -/
theorem bookRoundSphere_isManifold :
    letI := bookRoundSphereChartedSpace
    IsManifold (modelWithCornersSelf 𝕜 ℂ) ∞ BookRoundSphere := by
  letI := bookRoundSphereChartedSpace
  apply isManifold_of_contDiffOn
  intro e f he hf
  change e = bookNorthSphereChart ∨ e = bookSouthSphereChart at he
  change f = bookNorthSphereChart ∨ f = bookSouthSphereChart at hf
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl
  · simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,
      Set.range_id,Set.inter_univ,Set.preimage_id_eq,id_eq] using chartSelf_smooth 𝕜 bookNorthSphereChart
  · simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,
      Set.range_id,Set.inter_univ,Set.preimage_id_eq,id_eq] using northToSouth_smooth 𝕜
  · simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,
      Set.range_id,Set.inter_univ,Set.preimage_id_eq,id_eq] using southToNorth_smooth 𝕜
  · simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,
      Set.range_id,Set.inter_univ,Set.preimage_id_eq,id_eq] using chartSelf_smooth 𝕜 bookSouthSphereChart
end Smooth

theorem bookRoundSphere_real_isManifold :
    letI := bookRoundSphereChartedSpace
    IsManifold 𝓘(ℝ,ℂ) ∞ BookRoundSphere :=
  bookRoundSphere_isManifold ℝ

theorem bookRoundSphere_complex_isManifold :
    letI := bookRoundSphereChartedSpace
    IsManifold 𝓘(ℂ,ℂ) ∞ BookRoundSphere :=
  bookRoundSphere_isManifold ℂ

#print axioms bookRoundSphereChartedSpace
#print axioms bookRoundSphere_isManifold
#print axioms bookRoundSphere_real_isManifold
#print axioms bookRoundSphere_complex_isManifold
end CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
