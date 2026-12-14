import CannasHarness.Chapter26ActualProductIntrinsicPerfect
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Closure under actual product of compact, finite-dimensional smooth
real Lie groups with perfect intrinsic Lie algebras. The carrier,
topology, atlas, operations and bracket here are their actual products. -/

namespace CannasHarness.Smooth.Ch26LieGroupProduct

open Ch26LieProduct
open scoped Manifold ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Keep the actual group and its chosen model/atlas, rather than
replacing it with its tangent algebra. -/
structure NativeCompactPerfectRealGroup where
  carrier : Type
  vectorModel : Type
  chartModel : Type
  [groupCarrier : Group carrier]
  [topologyCarrier : TopologicalSpace carrier]
  [hausdorff : T2Space carrier]
  [normModel : NormedAddCommGroup vectorModel]
  [spaceModel : NormedSpace ℝ vectorModel]
  [topologyChart : TopologicalSpace chartModel]
  [atlas : ChartedSpace chartModel carrier]
  model : ModelWithCorners ℝ vectorModel chartModel
  [complete : CompleteSpace vectorModel]
  [finiteModel : FiniteDimensional ℝ vectorModel]
  [boundaryless : model.Boundaryless]
  [smooth : LieGroup model ∞ carrier]
  [smoothThree : LieGroup model (minSmoothness ℝ 3) carrier]
  [compact : CompactSpace carrier]
  perfect : bracketSpan (GroupLieAlgebra model carrier) = ⊤

private theorem nativeSmoothThree
    {E H G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace G] [Group G] [ChartedSpace H G]
    (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] :
    LieGroup I (minSmoothness ℝ 3) G := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

/-- The two finite generation witnesses generate the actual product
through coordinate inclusions, without needing a restored product module. -/
private theorem nativeProductFiniteDimensional
    {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] : FiniteDimensional ℝ (E × F) := by
  let L := LinearMap.inl ℝ E F
  let R := LinearMap.inr ℝ E F
  have hL : ((⊤ : Submodule ℝ E).map L).FG := Module.Finite.fg_top.map L
  have hR : ((⊤ : Submodule ℝ F).map R).FG := Module.Finite.fg_top.map R
  have hsum : (⊤ : Submodule ℝ E).map L ⊔ (⊤ : Submodule ℝ F).map R = ⊤ := by
    apply top_unique
    intro v _
    apply Submodule.mem_sup.mpr
    refine ⟨L v.1, Submodule.mem_map.mpr ⟨v.1, Submodule.mem_top, rfl⟩,
      R v.2, Submodule.mem_map.mpr ⟨v.2, Submodule.mem_top, rfl⟩, ?_⟩
    change (v.1,0) + (0,v.2) = v
    exact Prod.ext (add_zero _) (zero_add _)
  exact ⟨hsum ▸ hL.sup hR⟩

def NativeCompactPerfectRealGroup.prod (a b : NativeCompactPerfectRealGroup) :
    NativeCompactPerfectRealGroup := by
  letI := a.groupCarrier
  letI := a.topologyCarrier
  letI := a.hausdorff
  letI := a.normModel
  letI := a.spaceModel
  letI := a.topologyChart
  letI := a.atlas
  letI := a.complete
  letI := a.finiteModel
  letI := a.boundaryless
  letI := a.smooth
  letI := a.smoothThree
  letI := a.compact
  letI := b.groupCarrier
  letI := b.topologyCarrier
  letI := b.hausdorff
  letI := b.normModel
  letI := b.spaceModel
  letI := b.topologyChart
  letI := b.atlas
  letI := b.complete
  letI := b.finiteModel
  letI := b.boundaryless
  letI := b.smooth
  letI := b.smoothThree
  letI := b.compact
  exact {
    carrier := a.carrier × b.carrier
    vectorModel := a.vectorModel × b.vectorModel
    chartModel := ModelProd a.chartModel b.chartModel
    model := a.model.prod b.model
    finiteModel := nativeProductFiniteDimensional
    smoothThree := nativeSmoothThree (a.model.prod b.model)
    perfect := native_product_intrinsic_perfect a.model b.model a.perfect b.perfect }

theorem NativeCompactPerfectRealGroup.prod_carrier (a b : NativeCompactPerfectRealGroup) :
    (a.prod b).carrier = (a.carrier × b.carrier) := rfl

#print axioms NativeCompactPerfectRealGroup.prod
#print axioms NativeCompactPerfectRealGroup.prod_carrier

end
end CannasHarness.Smooth.Ch26LieGroupProduct
