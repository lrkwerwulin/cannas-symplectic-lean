import CannasHarness.Chapter24ActualOrdinaryProjectivePivots
import Mathlib.Data.Fin.SuccPred
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! The analytic atlas on the actual all-one projective orbit set. All charts have
one common model ℂ^n by the explicit skip-pivot coordinate permutation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

noncomputable section
open Set
open scoped Manifold ContDiff
namespace CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas

open Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization
  Chapter24WeightedFiniteCoordinateChart Chapter24ActualOrdinaryProjectivePivots

variable {n : ℕ}

abbrev OrdinaryProjectiveModel (n : ℕ) := Fin n → ℂ

/-- Order-preserving label map that removes the actual pivot. -/
def ordinarySkipPivot (i : Fin (n + 1)) : Fin n ≃ {j : Fin (n + 1) // j ≠ i} :=
  Equiv.ofBijective (fun k ↦ ⟨i.succAbove k,Fin.succAbove_ne _ _⟩) ⟨
    fun _ _ h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h),
    fun j ↦ by
      obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq j.property
      exact ⟨k, Subtype.ext hk⟩⟩

/-- This changes coordinate labels, not the original quotient topology. -/
def ordinaryModelEquiv (i : Fin (n + 1)) : Transverse i ≃L[ℂ] OrdinaryProjectiveModel n where
  toFun a k := a (ordinarySkipPivot i k)
  invFun a k := a ((ordinarySkipPivot i).symm k)
  left_inv a := by funext k; simp
  right_inv a := by funext k; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun k ↦ continuous_apply (ordinarySkipPivot i k)
  continuous_invFun := continuous_pi fun k ↦ continuous_apply ((ordinarySkipPivot i).symm k)

/-- Original pivot charts put in a common finite-dimensional analytic model. -/
def ordinaryStdChart (i : Fin (n + 1)) :
    OpenPartialHomeomorph (ActualOrdinaryProjective n) (OrdinaryProjectiveModel n) :=
  (ordinaryPivotChart i).transHomeomorph (ordinaryModelEquiv i).toHomeomorph

@[simp] theorem ordinaryStdChart_source (i : Fin (n + 1)) :
    (ordinaryStdChart i).source = coordinatePatch (ordinaryWeights (n + 1)) i :=
  ordinaryPivotChart_source i

@[simp] theorem ordinaryStdChart_target (i : Fin (n + 1)) :
    (ordinaryStdChart i).target = univ := by
  change (ordinaryModelEquiv i).symm ⁻¹' (ordinaryPivotChart i).target = univ
  rw [ordinaryPivotChart_target,preimage_univ]

theorem ordinaryStdChart_mk (i : Fin (n + 1)) (z : NonzeroVector (n + 1)) (hz : z.val i ≠ 0)
    (k : Fin n) :
    ordinaryStdChart i (complexQuotientMk (ordinaryWeights (n + 1)) z) k =
      z.val (i.succAbove k) / z.val i := by
  change ordinaryPivotChart i (complexQuotientMk (ordinaryWeights (n + 1)) z)
    (ordinarySkipPivot i k) = _
  rw [ordinaryPivotChart_mk i z hz]
  rfl

theorem ordinaryStdTransition_source (i j : Fin (n + 1)) :
    ((ordinaryStdChart i).symm.trans (ordinaryStdChart j)).source =
      (ordinaryModelEquiv i).symm ⁻¹' ordinaryRatioDomain i j := by
  ext a
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    ordinaryStdChart_target, ordinaryStdChart_source]
  change (a ∈ (univ : Set (OrdinaryProjectiveModel n)) ∧
    ordinaryPivotPoint i ((ordinaryModelEquiv i).symm a) ∈
      coordinatePatch (ordinaryWeights (n + 1)) j) ↔
    (sliceVector i ((ordinaryModelEquiv i).symm a)).val j ≠ 0
  simpa only [Set.mem_univ,true_and,ordinaryPivotPoint] using
    (mem_coordinatePatch_mk_iff (ordinaryWeights (n + 1)) j
      (sliceVector i ((ordinaryModelEquiv i).symm a)))

theorem ordinaryStdTransition_contDiff (i j : Fin (n + 1)) :
    ContDiffOn ℂ ω (((ordinaryStdChart i).symm.trans (ordinaryStdChart j)) :
      OrdinaryProjectiveModel n → OrdinaryProjectiveModel n)
      ((ordinaryStdChart i).symm.trans (ordinaryStdChart j)).source := by
  rw [ordinaryStdTransition_source]
  have hi : ContDiff ℂ ω ((ordinaryModelEquiv i).symm : OrdinaryProjectiveModel n → Transverse i) :=
    (ordinaryModelEquiv i).symm.toContinuousLinearMap.contDiff
  have hj : ContDiff ℂ ω (ordinaryModelEquiv j : Transverse j → OrdinaryProjectiveModel n) :=
    (ordinaryModelEquiv j).toContinuousLinearMap.contDiff
  have hinner := (ordinaryRatioTransition_contDiff i j).comp hi.contDiffOn (fun _ h ↦ h)
  refine (hj.comp_contDiffOn hinner).congr ?_
  intro a ha
  change (ordinaryModelEquiv j)
    (ordinaryPivotChart j ((ordinaryPivotChart i).symm ((ordinaryModelEquiv i).symm a))) =
    (ordinaryModelEquiv j) (ordinaryRatioTransition i j ((ordinaryModelEquiv i).symm a))
  exact congrArg (ordinaryModelEquiv j : Transverse j → OrdinaryProjectiveModel n)
    (ordinaryPivotTransition_eq i j ha)

/-- The genuine pivot chart family covers each point of the existing complex-unit quotient. -/
theorem ordinaryStdChart_covers (q : ActualOrdinaryProjective n) :
    ∃ i : Fin (n + 1), q ∈ (ordinaryStdChart i).source := by
  have h : q ∈ ⋃ i : Fin (n + 1), coordinatePatch (ordinaryWeights (n + 1)) i := by
    rw [coordinatePatches_cover]
    exact mem_univ _
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  exact ⟨i,by rwa [ordinaryStdChart_source]⟩

/-- A native charted space on the literal ordinary projective quotient. -/
@[reducible] def actualOrdinaryProjectiveChartedSpace (n : ℕ) :
    ChartedSpace (OrdinaryProjectiveModel n) (ActualOrdinaryProjective n) where
  atlas := range ordinaryStdChart
  chartAt q := ordinaryStdChart (Classical.choose (ordinaryStdChart_covers q))
  mem_chart_source q := Classical.choose_spec (ordinaryStdChart_covers q)
  chart_mem_atlas q := mem_range_self (Classical.choose (ordinaryStdChart_covers q))

/-- Actual complex-analytic manifold on the original all-one quotient. Its compatibility
comes from the exact full-overlap ratios, not an assumed manifold instance. -/
theorem actualOrdinaryProjective_isManifold (n : ℕ) :
    letI := actualOrdinaryProjectiveChartedSpace n
    IsManifold (𝓘(ℂ,OrdinaryProjectiveModel n)) ω (ActualOrdinaryProjective n) := by
  letI := actualOrdinaryProjectiveChartedSpace n
  apply isManifold_of_contDiffOn (𝓘(ℂ,OrdinaryProjectiveModel n)) ω (ActualOrdinaryProjective n)
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,
    ModelWithCorners.range_eq_univ,range_id,preimage_id,inter_univ]
    using ordinaryStdTransition_contDiff i j

#print axioms ordinarySkipPivot
#print axioms ordinaryModelEquiv
#print axioms ordinaryStdChart_mk
#print axioms ordinaryStdTransition_source
#print axioms ordinaryStdTransition_contDiff
#print axioms actualOrdinaryProjectiveChartedSpace
#print axioms actualOrdinaryProjective_isManifold
end CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas
