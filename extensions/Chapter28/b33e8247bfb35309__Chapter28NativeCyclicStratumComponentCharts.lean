import CannasHarness.Chapter28NativeCyclicStratumComponentRank
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeCyclicStratumComponentCharts
open CannasHarness.Chapter28NativeCyclicStratumCharts
open CannasHarness.Chapter28NativeCyclicStratumComponentRank

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable {S : Set M} {f : M → M}
local notation "K" => nativeCyclicStratumModel (E:=E) f
local notation "C" => connectedComponent
variable (A : (p : S) → ActualCyclicStratumChart (E:=E) S f p)

/-- The actual connected component, open in the original stratum with
its inherited topology. It is not an abstract homeomorphic model. -/
def cyclicStratumComponentOpens (p : S) : TopologicalSpace.Opens S :=
  ⟨C p,(cyclicStratum_connectedComponent_open_pathConnected A p).1⟩

variable [FiniteDimensional ℝ E]

/-- Same model for every actual chart center in this one component:
the genuine fixed space at the chosen base center p. -/
def cyclicStratumComponentModelEquiv (p : S) (q : C p) : K (q:S) ≃L[ℝ] K p :=
  ContinuousLinearEquiv.ofFinrankEq (cyclicStratum_finrank_constant_on_component A p q)

def cyclicStratumComponentChart (p : S) (q : C p) : OpenPartialHomeomorph (C p) (K p) :=
  OpenPartialHomeomorph.transHomeomorph
    ((A q.1).chart.subtypeRestr (s:=cyclicStratumComponentOpens A p) ⟨⟨p,mem_connectedComponent⟩⟩)
    (cyclicStratumComponentModelEquiv A p q).toHomeomorph

theorem cyclicStratumComponentChart_source (p : S) (q : C p) :
    (cyclicStratumComponentChart A p q).source = (Subtype.val : C p → S) ⁻¹' (A q.1).chart.source := by
  unfold cyclicStratumComponentChart
  exact OpenPartialHomeomorph.subtypeRestr_source _ _

theorem cyclicStratumComponentChart_center (p : S) (q : C p) :
    q ∈ (cyclicStratumComponentChart A p q).source ∧ cyclicStratumComponentChart A p q q = 0 := by
  constructor
  · rw [cyclicStratumComponentChart_source]
    exact (A q.1).center_chart
  · change cyclicStratumComponentModelEquiv A p q ((A q.1).chart q.1) = 0
    rw [(A q.1).center_chart_zero,map_zero]

theorem cyclicStratumComponentChart_forward (p : S) (q r : C p) :
    cyclicStratumComponentChart A p q r = cyclicStratumComponentModelEquiv A p q ((A q.1).chart r.1) :=
  rfl

/-- Both overlap coordinates really lie in the original chart. The
component inverse equality is only asserted on the actual target. -/
theorem cyclicStratumComponentChart_inverse (p : S) (q : C p) (v : K p)
    (hv : v ∈ (cyclicStratumComponentChart A p q).target) :
    (cyclicStratumComponentModelEquiv A p q).symm v ∈ (A q.1).chart.target ∧
      ((cyclicStratumComponentChart A p q).symm v : S) =
        (A q.1).chart.symm ((cyclicStratumComponentModelEquiv A p q).symm v) := by
  let c := cyclicStratumComponentChart A p q
  let e := (A q.1).chart
  let L := cyclicStratumComponentModelEquiv A p q
  have hq : (c.symm v : S) ∈ e.source := by
    have h := c.map_target hv
    rwa [cyclicStratumComponentChart_source] at h
  have hF : L (e (c.symm v : S)) = v := c.right_inv hv
  have h : e (c.symm v : S) = L.symm v :=
    L.injective (hF.trans (L.apply_symm_apply v).symm)
  exact ⟨h ▸ e.map_source hq,(e.left_inv hq).symm.trans (congrArg (e.symm : _ → S) h)⟩

/-- The real component charts on the literal inherited carrier,
using only continuous linear changes to the common model. -/
@[reducible] def cyclicStratumComponentChartedSpace (p : S) : ChartedSpace (K p) (C p) where
  atlas := Set.range (cyclicStratumComponentChart A p)
  chartAt := cyclicStratumComponentChart A p
  mem_chart_source q := (cyclicStratumComponentChart_center A p q).1
  chart_mem_atlas q := mem_range_self q

#print axioms cyclicStratumComponentOpens
#print axioms cyclicStratumComponentModelEquiv
#print axioms cyclicStratumComponentChart_source
#print axioms cyclicStratumComponentChart_center
#print axioms cyclicStratumComponentChart_forward
#print axioms cyclicStratumComponentChart_inverse
#print axioms cyclicStratumComponentChartedSpace
end CannasHarness.Chapter28NativeCyclicStratumComponentCharts
