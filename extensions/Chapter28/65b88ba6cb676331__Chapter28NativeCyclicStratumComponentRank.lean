import CannasHarness.Chapter28NativeCyclicStratumOverlaps
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.LocPathConnected
import Mathlib.Topology.LocallyConstant.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeCyclicStratumComponentRank
open CannasHarness.Chapter28NativeCyclicStratumCharts
open CannasHarness.Chapter28NativeCyclicStratumOverlaps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable {S : Set M} {f : M → M}
local notation "K" => nativeCyclicStratumModel (E:=E) f
variable (A : (p : S) → ActualCyclicStratumChart (E:=E) S f p)
include A

/-- True path-connected local neighborhoods, obtained by pulling a
small convex ball back by the inverse of the actual subtype chart.
The result can be shrunk inside any prescribed inherited neighborhood. -/
theorem exists_cyclicStratum_open_pathNeighborhood (p : S) (V : Set S) (hV : V ∈ 𝓝 p) :
    ∃ U : Set S, IsOpen U ∧ p ∈ U ∧ U ⊆ V ∧ IsPathConnected U := by
  obtain ⟨W,hWV,hW,hpW⟩ := mem_nhds_iff.mp hV
  let e := (A p).chart
  have hp : p ∈ e.source := (A p).center_chart
  have hZero : e p = 0 := (A p).center_chart_zero
  have hO : IsOpen (e '' (W ∩ e.source)) :=
    e.isOpen_image_of_subset_source (hW.inter e.open_source) inter_subset_right
  have hz : (0 : K p) ∈ e '' (W ∩ e.source) := ⟨p,⟨hpW,hp⟩,hZero⟩
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hO 0 hz
  let B := Metric.ball (0 : K p) r
  have hb : B ⊆ e.target := by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := hB hv
    exact e.map_source hq.2
  have h0B : (0 : K p) ∈ B := Metric.mem_ball_self hr
  refine ⟨e.symm '' B, e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hb, ?_, ?_, ?_⟩
  · refine ⟨0,h0B,?_⟩
    rw [← hZero,e.left_inv hp]
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨q,hq,rfl⟩ := hB hv
    rw [e.left_inv hq.2]
    exact hWV hq.1
  · exact ((convex_ball (0 : K p) r).isPathConnected ⟨0,h0B⟩).image'
      (e.continuousOn_symm.mono hb)

/-- The local inverse balls certify the actual inherited stratum is
locally path connected, without already installing a common model. -/
theorem cyclicStratum_locPathConnectedSpace : LocPathConnectedSpace S := by
  constructor
  intro p
  rw [Filter.hasBasis_self]
  intro V hV
  obtain ⟨U,hU,hp,hsub,hpath⟩ := exists_cyclicStratum_open_pathNeighborhood A p V hV
  exact ⟨U,hU.mem_nhds hp,hpath,hsub⟩

theorem cyclicStratum_connectedComponent_open_pathConnected (p : S) :
    IsOpen (connectedComponent p) ∧ IsPathConnected (connectedComponent p) := by
  letI : LocPathConnectedSpace S := cyclicStratum_locPathConnectedSpace A
  rw [← pathComponent_eq_connectedComponent p]
  exact ⟨IsOpen.pathComponent p,isPathConnected_pathComponent⟩

/-- The true derivative of the actual overlap gives equal fixed-space
rank when the second center lies in the first chart. No claim about
continuity of a global coordinate representation of the action jet. -/
theorem cyclicStratum_finrank_eq_of_mem_chart (p q : S) (hq : q ∈ (A p).chart.source) :
    Module.finrank ℝ (K q) = Module.finrank ℝ (K p) := by
  let v := (A p).chart q
  have hv : v ∈ (cyclicStratumTransition (A p) (A q)).source := by
    apply (cyclicStratumTransition_source_iff (A p) (A q) v).mpr
    refine ⟨(A p).chart.map_source hq,?_⟩
    change (A p).chart.symm ((A p).chart q) ∈ (A q).chart.source
    rw [(A p).chart.left_inv hq]
    exact (A q).center_chart
  obtain ⟨L,_,_⟩ := cyclicStratumTransition_derivative_equiv (A p) (A q) v hv
  exact L.symm.toLinearEquiv.finrank_eq

theorem cyclicStratum_finrank_locallyConstant :
    IsLocallyConstant (fun q : S ↦ Module.finrank ℝ (K q)) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro p
  exact ⟨(A p).chart.source,(A p).chart.open_source,(A p).center_chart,
    fun q hq ↦ cyclicStratum_finrank_eq_of_mem_chart A p q hq⟩

theorem cyclicStratum_finrank_constant_on_component (p : S) (q : connectedComponent p) :
    Module.finrank ℝ (K (q:S)) = Module.finrank ℝ (K p) :=
  (cyclicStratum_finrank_locallyConstant A).apply_eq_of_isPreconnected
    isPreconnected_connectedComponent q.property mem_connectedComponent

#print axioms exists_cyclicStratum_open_pathNeighborhood
#print axioms cyclicStratum_locPathConnectedSpace
#print axioms cyclicStratum_connectedComponent_open_pathConnected
#print axioms cyclicStratum_finrank_eq_of_mem_chart
#print axioms cyclicStratum_finrank_locallyConstant
#print axioms cyclicStratum_finrank_constant_on_component
end CannasHarness.Chapter28NativeCyclicStratumComponentRank
