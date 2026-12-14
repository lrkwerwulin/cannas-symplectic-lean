import CannasHarness.Chapter28ActualNativeComparisonAtlas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualComparisonCoveredRangeEquality
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeComparisonAtlas

variable {ι G V E F M P : Type} [TopologicalSpace V] [T2Space V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P] [CompactSpace P]

/-- A true saturated target cover makes its attained range open
relative to the original source range. It is also closed there
by compactness. If the source range is preconnected, no additional
source values can be missed once even one target value is attained. -/
theorem actualNativeComparisonAtlas_ranges_equal_of_preconnectedSource
    {a : G → M → M} {b : G → P → P} {μ : M → V} {ν : P → V} {Ω : Form E M 2} {Λ : Form F P 2}
    (A : ActualNativeComparisonAtlas ι a b μ ν Ω Λ) (hν : Continuous ν)
    (hConn : IsPreconnected (range μ)) (hne : (range ν).Nonempty)
    (hCover : range ν ⊆ A.openValues) :
    range μ = range ν := by
  have hSame : range μ ∩ A.openValues = range ν :=
    (A.attained_eq_range.symm.trans A.attained_eq_target.2).trans (inter_eq_left.mpr hCover)
  have hSub : range ν ⊆ range μ := fun x hx ↦ (show x ∈ range μ ∩ A.openValues from hSame.symm ▸ hx).1
  let Z := (Subtype.val : ↥(range μ) → V) ⁻¹' range ν
  have hZ : Z = (Subtype.val : ↥(range μ) → V) ⁻¹' A.openValues := by
    ext x
    change x.val ∈ range ν ↔ x.val ∈ A.openValues
    exact ⟨fun h ↦ hCover h,fun h ↦ hSame ▸ ⟨x.property,h⟩⟩
  have hZO : IsOpen Z := hZ.symm ▸ A.openValues_isOpen.preimage continuous_subtype_val
  have hZC : IsClosed Z := (isCompact_range hν).isClosed.preimage continuous_subtype_val
  obtain ⟨y,hy⟩ := hne
  letI : PreconnectedSpace ↥(range μ) := isPreconnected_iff_preconnectedSpace.mp hConn
  have hAll : Z = univ := (show IsClopen Z from ⟨hZC,hZO⟩).eq_univ ⟨⟨y,hSub hy⟩,hy⟩
  refine Subset.antisymm ?_ hSub
  intro x hx
  change (⟨x,hx⟩ : ↥(range μ)) ∈ Z
  exact hAll.symm ▸ mem_univ _

#print axioms actualNativeComparisonAtlas_ranges_equal_of_preconnectedSource
end CannasHarness.Chapter28ActualComparisonCoveredRangeEquality
