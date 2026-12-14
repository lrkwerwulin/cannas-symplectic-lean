import CannasHarness.Chapter28NativeCyclicStratumComponentCharts

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeCyclicStratumComponentManifold
open CannasHarness.Chapter28NativeCyclicStratumCharts
open CannasHarness.Chapter28NativeCyclicStratumChartJets
open CannasHarness.Chapter28NativeCyclicStratumOverlaps
open CannasHarness.Chapter28NativeCyclicStratumComponentCharts

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable {S : Set M} {f : M → M}
local notation "K" => nativeCyclicStratumModel (E:=E) f
local notation "C" => connectedComponent
local notation "IE" => 𝓘(ℝ,E)
variable (A : (p : S) → ActualCyclicStratumChart (E:=E) S f p)

def cyclicStratumComponentTransition (p : S) (q r : C p) : OpenPartialHomeomorph (K p) (K p) :=
  (cyclicStratumComponentChart A p q).symm.trans (cyclicStratumComponentChart A p r)

/-- The actual transition on the actual component uses the old true
overlap through S and the two proved real linear model changes.
Membership in the original overlap is verified, not assumed. -/
theorem cyclicStratumComponentTransition_readout (p : S) (q r : C p) (v : K p)
    (hv : v ∈ (cyclicStratumComponentTransition A p q r).source) :
    let w := (cyclicStratumComponentModelEquiv A p q).symm v
    w ∈ (cyclicStratumTransition (A q.1) (A r.1)).source ∧
      cyclicStratumComponentTransition A p q r v =
        cyclicStratumComponentModelEquiv A p r (cyclicStratumTransition (A q.1) (A r.1) w) := by
  let Q := cyclicStratumComponentChart A p q
  let R := cyclicStratumComponentChart A p r
  let x := Q.symm v
  have hvQ : v ∈ Q.target := hv.1
  have hxR : x ∈ R.source := hv.2
  have hOriginal : (x:S) ∈ (A r.1).chart.source := by
    simpa only [R,cyclicStratumComponentChart_source,mem_preimage] using hxR
  obtain ⟨hw,hx⟩ := cyclicStratumComponentChart_inverse A p q v hvQ
  refine ⟨(cyclicStratumTransition_source_iff _ _ _).mpr ⟨hw,hx ▸ hOriginal⟩,?_⟩
  change R x = cyclicStratumComponentModelEquiv A p r
    ((A r.1).chart ((A q.1).chart.symm ((cyclicStratumComponentModelEquiv A p q).symm v)))
  rw [cyclicStratumComponentChart_forward,hx]

theorem cyclicStratumComponentTransition_contDiffOn (p : S) (q r : C p) :
    ContDiffOn ℝ ∞ (cyclicStratumComponentTransition A p q r)
      (cyclicStratumComponentTransition A p q r).source := by
  let B := cyclicStratumTransition (A q.1) (A r.1)
  let L := cyclicStratumComponentModelEquiv A p q
  let P := cyclicStratumComponentModelEquiv A p r
  let U := (cyclicStratumComponentTransition A p q r).source
  have hB : ContDiffOn ℝ ∞ (B : K q.1 → K r.1) B.source :=
    (cyclicStratumTransition_contMDiffOn (A q.1) (A r.1)).contDiffOn
  have hImg : MapsTo L.symm U B.source := fun v hv ↦
    (cyclicStratumComponentTransition_readout A p q r v hv).1
  have h := P.contDiff.comp_contDiffOn (hB.comp L.symm.contDiff.contDiffOn hImg)
  exact h.congr fun v hv ↦ (cyclicStratumComponentTransition_readout A p q r v hv).2

/-- One actual native manifold on each original connected component,
using the common fixed space of its actual chosen point. -/
theorem cyclicStratumComponent_isManifold (p : S) :
    letI := cyclicStratumComponentChartedSpace A p
    IsManifold 𝓘(ℝ,K p) ∞ (C p) := by
  letI := cyclicStratumComponentChartedSpace A p
  apply isManifold_of_contDiffOn
  intro c d hc hd
  change c ∈ Set.range (cyclicStratumComponentChart A p) at hc
  change d ∈ Set.range (cyclicStratumComponentChart A p) at hd
  obtain ⟨q,rfl⟩ := hc
  obtain ⟨r,rfl⟩ := hd
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_def, id_eq,
    Set.preimage_id, Set.range_id, Set.inter_univ, cyclicStratumComponentTransition] using
    cyclicStratumComponentTransition_contDiffOn A p q r

/-- The actual iterated subtype inclusion into the original ambient
M is native smooth on the installed component atlas. -/
theorem cyclicStratumComponent_inclusion_contMDiff (p : S) :
    letI := cyclicStratumComponentChartedSpace A p
    ContMDiff 𝓘(ℝ,K p) IE ∞ (fun q : C p ↦ ((q:S):M)) := by
  letI := cyclicStratumComponentChartedSpace A p
  letI := cyclicStratumComponent_isManifold A p
  intro q
  let F := cyclicStratumComponentChart A p q
  let L := cyclicStratumComponentModelEquiv A p q
  have hq : q ∈ F.source := (cyclicStratumComponentChart_center A p q).1
  have hF : ContMDiffAt 𝓘(ℝ,K p) 𝓘(ℝ,K p) ∞ F q :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (I:=𝓘(ℝ,K p)) q) hq
  have hL : ContMDiff 𝓘(ℝ,K p) 𝓘(ℝ,K (q:S)) ∞ L.symm := L.symm.contDiff.contMDiff
  have hT : L.symm (F q) ∈ (A q.1).chart.target :=
    (cyclicStratumComponentChart_inverse A p q (F q) (F.map_source hq)).1
  have hB := (cyclicStratumActualParameter_contMDiffOn (A q.1)).contMDiffAt
    ((A q.1).chart.open_target.mem_nhds hT)
  apply (hB.comp q (hL.contMDiffAt.comp q hF)).congr_of_eventuallyEq
  filter_upwards [F.open_source.mem_nhds hq] with r hr
  have he := (cyclicStratumComponentChart_inverse A p q (F r) (F.map_source hr)).2
  have he' : (r:S) = (A q.1).chart.symm (L.symm (F r)) := by
    change (F.symm (F r) : S) = _ at he
    rwa [F.left_inv hr] at he
  exact congrArg (fun x : S ↦ (x:M)) he'

#print axioms cyclicStratumComponentTransition_readout
#print axioms cyclicStratumComponentTransition_contDiffOn
#print axioms cyclicStratumComponent_isManifold
#print axioms cyclicStratumComponent_inclusion_contMDiff
end CannasHarness.Chapter28NativeCyclicStratumComponentManifold
