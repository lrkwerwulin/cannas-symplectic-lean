import CannasHarness.HW23ActualFreeCircleOrbitTransition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! A smooth atlas on the literal orbit quotient. Coordinate changes come
from the actual native phase decomposition of the original action. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 95000
noncomputable section
open Set Function Topology TopologicalSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.HW23
open Smooth.Ch30ActualNativeOrbitWindow

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M]
local notation "SD" => EuclideanSpace ℝ (Fin 1)
local notation "IC" => 𝓘(ℝ,SD)
local notation "IM" => 𝓘(ℝ,E)
local notation "Q" => Quotient (MulAction.orbitRel Circle M)
local notation "B" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
local notation "IB" => 𝓘(ℝ,B)

namespace ActualStockFreeCircleWindow
variable {p r : M} (V : ActualStockFreeCircleWindow (E:=E) p)
  (W : ActualStockFreeCircleWindow (E:=E) r)
local instance (U : ActualStockFreeCircleWindow (E:=E) p) : ChartedSpace U.normal U.base :=
  TopologicalSpace.Opens.instChartedSpace (H:=U.normal) U.base
local instance (U : ActualStockFreeCircleWindow (E:=E) p) : ChartedSpace U.normal U.slice :=
  actualNativeTwoOpenLevelsChart (E:=U.normal) U.outer U.slice
local instance (U : ActualStockFreeCircleWindow (E:=E) p) : Nonempty U.slice := ⟨U.origin⟩

def normalEquiv : V.normal ≃L[ℝ] B :=
  ContinuousLinearEquiv.ofFinrankEq (V.normal_finrank.trans finrank_euclideanSpace_fin.symm)

def encode (x : V.slice) : B := V.normalEquiv x.val.val.val

theorem encode_smooth : ContMDiff 𝓘(ℝ,V.normal) IB ∞ V.encode :=
  V.normalEquiv.toContinuousLinearMap.contDiff.contMDiff.comp
    (contMDiff_subtype_val.comp (contMDiff_subtype_val.comp contMDiff_subtype_val))

theorem encode_openEmbedding : IsOpenEmbedding V.encode :=
  V.normalEquiv.toHomeomorph.isOpenEmbedding.comp
    (V.base.isOpen.isOpenEmbedding_subtypeVal.comp
      (V.outer.isOpen.isOpenEmbedding_subtypeVal.comp V.slice.isOpen.isOpenEmbedding_subtypeVal))

def coordinate : OpenPartialHomeomorph V.slice B :=
  V.encode_openEmbedding.toOpenPartialHomeomorph V.encode

theorem coordinate_source : V.coordinate.source = univ := rfl

theorem coordinate_target : V.coordinate.target = range V.encode :=
  V.encode_openEmbedding.toOpenPartialHomeomorph_target _

theorem coordinate_inverse_smooth :
    ContMDiffOn IB 𝓘(ℝ,V.normal) ∞ V.coordinate.symm V.coordinate.target := by
  intro x hx
  apply (ContMDiffWithinAt.subtypeVal_comp_iff V.slice _ _ _).mp
  apply (ContMDiffWithinAt.subtypeVal_comp_iff V.outer _ _ _).mp
  apply (ContMDiffWithinAt.subtypeVal_comp_iff V.base _ _ _).mp
  have hs : ContMDiff IB 𝓘(ℝ,V.normal) ∞ (V.normalEquiv.symm : B → V.normal) :=
    V.normalEquiv.symm.toContinuousLinearMap.contDiff.contMDiff
  refine (hs x).contMDiffWithinAt.congr ?_ ?_
  all_goals
    first | intro y hy | skip
    apply V.normalEquiv.injective
    rw [V.normalEquiv.apply_symm_apply]
    exact V.coordinate.right_inv (by assumption)

variable [ContinuousConstSMul Circle M]

def anchorHomeomorph : OpenPartialHomeomorph V.slice Q :=
  V.orbitAnchor_openEmbedding.toOpenPartialHomeomorph V.orbitAnchor

omit [FiniteDimensional ℝ E] in
theorem anchorHomeomorph_source : V.anchorHomeomorph.source = univ := rfl

omit [FiniteDimensional ℝ E] in
theorem anchorHomeomorph_target : V.anchorHomeomorph.target = range V.orbitAnchor :=
  V.orbitAnchor_openEmbedding.toOpenPartialHomeomorph_target _

def quotientChart : OpenPartialHomeomorph Q B :=
  V.anchorHomeomorph.symm.trans V.coordinate

theorem quotientChart_source : V.quotientChart.source = range V.orbitAnchor := by
  rw [quotientChart,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,
    V.anchorHomeomorph_target,V.coordinate_source,preimage_univ,inter_univ]

theorem quotientChart_target : V.quotientChart.target = V.coordinate.target := by
  rw [quotientChart,OpenPartialHomeomorph.trans_target,OpenPartialHomeomorph.symm_target,
    V.anchorHomeomorph_source,preimage_univ,inter_univ]

theorem quotientChart_apply_anchor (x : V.slice) : V.quotientChart (V.orbitAnchor x) = V.encode x := by
  change V.encode (V.anchorHomeomorph.symm (V.orbitAnchor x)) = V.encode x
  exact congrArg V.encode (V.orbitAnchor_openEmbedding.toOpenPartialHomeomorph_left_inv V.orbitAnchor)

theorem quotientChart_symm_apply (x : B) :
    V.quotientChart.symm x = V.orbitAnchor (V.coordinate.symm x) := rfl

theorem quotientChart_transition (x : (V.quotientChart.symm.trans W.quotientChart).source) :
    V.coordinate.symm x.val ∈ V.overlap W := by
  have hx : V.quotientChart.symm x.val ∈ W.quotientChart.source := x.property.2
  rw [W.quotientChart_source] at hx
  exact (V.mem_overlap_iff W _).mpr hx

theorem quotientChart_inter_contDiff :
    ContDiffOn ℝ ∞ (V.quotientChart.symm.trans W.quotientChart)
      (V.quotientChart.symm.trans W.quotientChart).source := by
  let S : Opens B := ⟨_,(V.quotientChart.symm.trans W.quotientChart).open_source⟩
  let d (x : S) : V.overlap W := ⟨V.coordinate.symm x.val,V.quotientChart_transition W x⟩
  have hm : MapsTo (Subtype.val : S → B) univ V.coordinate.target := by
    intro x _
    have hx := x.property
    change x.val ∈ (V.quotientChart.symm.trans W.quotientChart).source at hx
    rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,V.quotientChart_target] at hx
    exact hx.1
  have hd : ContMDiff IB 𝓘(ℝ,V.normal) ∞ d := by
    apply (ContMDiff.subtypeVal_comp_iff (V.overlap W) _).mp
    exact contMDiffOn_univ.mp (V.coordinate_inverse_smooth.comp contMDiff_subtype_val.contMDiffOn hm)
  have ht : ContMDiff IB IB ∞ (W.encode ∘ V.transition W ∘ d) :=
    W.encode_smooth.comp (V.transition_smooth W |>.comp hd)
  apply ContMDiffOn.contDiffOn
  intro x hx
  let y : S := ⟨x,hx⟩
  have e : ((fun x : B => (V.quotientChart.symm.trans W.quotientChart) x) ∘
    (Subtype.val : S → B)) = W.encode ∘ V.transition W ∘ d := by
    funext q
    change W.quotientChart (V.orbitAnchor (V.coordinate.symm q.val)) =
      W.encode (V.transition W (d q))
    rw [← V.transition_anchor W (d q)]
    exact W.quotientChart_apply_anchor _
  have hs : ContMDiff IB IB ∞ (fun z : S => (V.quotientChart.symm.trans W.quotientChart) z.val) := by
    change ContMDiff IB IB ∞ ((fun z : B => (V.quotientChart.symm.trans W.quotientChart) z) ∘ Subtype.val)
    rwa [e]
  exact (contMDiffAt_subtype_iff (x:=y).mp (hs y)).contMDiffWithinAt

end ActualStockFreeCircleWindow

variable [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [ContinuousConstSMul Circle M]

def hw23ChosenFreeCircleWindow
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (p : M) :
    ActualStockFreeCircleWindow (E:=E) p :=
  Classical.choice (exists_hw23ActualStockFreeCircleWindow h p (free p))

theorem hw23ActualCircleCover
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (q : Q) :
    ∃ V : Σ p : M, ActualStockFreeCircleWindow (E:=E) p, q ∈ V.2.quotientChart.source := by
  obtain ⟨p,hp⟩ := Quotient.exists_rep q
  let V := hw23ChosenFreeCircleWindow h free p
  have he : V.sliceSection V.origin = p := V.center
  refine ⟨⟨p,V⟩,?_⟩
  rw [V.quotientChart_source]
  exact ⟨V.origin,(congrArg hw23ActualCircleOrbitClass he).trans hp⟩

/-- All actual invariant local products are in the atlas on the
topological quotient by the original action. -/
@[reducible]
def hw23ActualFreeCircleOrbitChartedSpace
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) : ChartedSpace B Q :=
  let C (q : Q) := Classical.choose (hw23ActualCircleCover h free q)
  { atlas := range (fun V : Σ p : M, ActualStockFreeCircleWindow (E:=E) p => V.2.quotientChart)
    chartAt := fun q => (C q).2.quotientChart
    mem_chart_source := fun q => Classical.choose_spec (hw23ActualCircleCover h free q)
    chart_mem_atlas := fun q => mem_range_self (C q) }

theorem hw23ActualFreeCircleOrbitIsManifold
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) :
    letI := hw23ActualFreeCircleOrbitChartedSpace h free
    IsManifold IB ∞ Q := by
  letI := hw23ActualFreeCircleOrbitChartedSpace h free
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨V,rfl⟩ ⟨W,rfl⟩
  change ContDiffOn ℝ ∞ (V.2.quotientChart.symm.trans W.2.quotientChart)
    ((V.2.quotientChart.symm.trans W.2.quotientChart).source ∩ range (id : B → B))
  rw [range_id,inter_univ]
  exact V.2.quotientChart_inter_contDiff W.2

#print axioms ActualStockFreeCircleWindow.encode_smooth
#print axioms ActualStockFreeCircleWindow.encode_openEmbedding
#print axioms ActualStockFreeCircleWindow.coordinate_source
#print axioms ActualStockFreeCircleWindow.coordinate_target
#print axioms ActualStockFreeCircleWindow.coordinate_inverse_smooth
#print axioms ActualStockFreeCircleWindow.anchorHomeomorph_source
#print axioms ActualStockFreeCircleWindow.anchorHomeomorph_target
#print axioms ActualStockFreeCircleWindow.quotientChart_source
#print axioms ActualStockFreeCircleWindow.quotientChart_target
#print axioms ActualStockFreeCircleWindow.quotientChart_apply_anchor
#print axioms ActualStockFreeCircleWindow.quotientChart_symm_apply
#print axioms ActualStockFreeCircleWindow.quotientChart_transition
#print axioms ActualStockFreeCircleWindow.quotientChart_inter_contDiff
#print axioms hw23ActualCircleCover
#print axioms hw23ActualFreeCircleOrbitIsManifold

end CannasHarness.HW23
