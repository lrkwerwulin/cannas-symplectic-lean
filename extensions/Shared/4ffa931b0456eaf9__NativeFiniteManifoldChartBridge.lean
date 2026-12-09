import CannasHarness.NativeFiniteChartAverage
import Mathlib.Order.Filter.Finite

open Filter
open scoped Topology
noncomputable section

namespace CannasHarness.NativeDelzant

variable {E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [TopologicalSpace M] [Group G] [Fintype G] [MulAction G M]

/-- The transported coordinate action, considered only as a germ where
the indicated partial chart and its inverse are valid. -/
def finiteCoordinateAction (e : OpenPartialHomeomorph M E) (g : G) (z : E) : E :=
  e (g • e.symm z)

omit [NormedSpace ℝ E] [CompleteSpace E] [Fintype G] in
/-- The group multiplication law is valid in an actual partial chart
on a common neighborhood, without requiring an invariant global chart. -/
theorem finiteCoordinateAction_eventually_mul (e : OpenPartialHomeomorph M E)
    {p : M} (hp : p ∈ e.source) (hfix : ∀ g : G, g • p = p)
    (hmul : ∀ g : G, ContinuousAt (fun x : M => g • x) p) (h : G) :
    ∀ᶠ z in 𝓝 (e p), ∀ g : G,
      finiteCoordinateAction e g (finiteCoordinateAction e h z) =
        finiteCoordinateAction e (g * h) z := by
  have ht : e p ∈ e.target := e.map_source hp
  have hsymm : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
    have H := e.symm.continuousAt ht
    rwa [ContinuousAt, e.left_inv hp] at H
  have hh : Tendsto (fun x : M => h • x) (𝓝 p) (𝓝 p) := by
    have H := hmul h
    rwa [ContinuousAt, hfix h] at H
  have hs : ∀ᶠ z in 𝓝 (e p), h • e.symm z ∈ e.source :=
    (hh.comp hsymm) (e.open_source.mem_nhds hp)
  filter_upwards [hs] with z hz g
  simp only [finiteCoordinateAction, e.left_inv hz, mul_smul]

/-- Genuine fixed-point germ triviality on a locally Euclidean space.
The assumptions are on the actual chart expressions of the original
action, not on arbitrary auxiliary coordinate maps. -/
theorem finiteManifoldAction_eventuallyEq_id (e : OpenPartialHomeomorph M E)
    {p : M} (hp : p ∈ e.source) (hfix : ∀ g : G, g • p = p)
    (hcont : ∀ g : G, ContinuousAt (fun x : M => g • x) p)
    (hder : ∀ g : G, HasStrictFDerivAt (finiteCoordinateAction e g)
      (ContinuousLinearMap.id ℝ E) (e p)) (h : G) :
    (fun m : M => h • m) =ᶠ[𝓝 p] id := by
  have hfx : ∀ g : G, finiteCoordinateAction e g (e p) = e p := by
    intro g
    simp only [finiteCoordinateAction, e.left_inv hp, hfix g]
  have hh := finiteChartAction_eventuallyEq_id (finiteCoordinateAction e) (e p)
    hfx hder (finiteCoordinateAction_eventually_mul e hp hfix hcont) h
  have hmain := (e.continuousAt hp).tendsto.eventually hh
  have hn : ∀ᶠ x in 𝓝 p, x ∈ e.source := e.open_source.mem_nhds hp
  have hs : Tendsto (fun x : M => h • x) (𝓝 p) (𝓝 p) := by
    have H := hcont h
    rwa [ContinuousAt, hfix h] at H
  filter_upwards [hn, hs hn, hmain] with x hx hx' he
  apply e.injOn hx' hx
  simpa only [finiteCoordinateAction, e.left_inv hx, id_eq] using he

end CannasHarness.NativeDelzant
