import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Native C∞ open-subtype coordinates and composition of true
open charts, used to assemble an actual Euclidean density chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
noncomputable section
open Set Filter Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle

variable {E F H A B C : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace A] [ChartedSpace E A]
  [TopologicalSpace B] [ChartedSpace F B]
  [TopologicalSpace C] [ChartedSpace H C]
local notation "IA" => 𝓘(ℝ,E)
local notation "IB" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,H)

theorem book_open_chart_inverse_subtype_apply (U : Opens A) (hU : Nonempty U) (x : A) (hx : x∈U) :
    ((U.openPartialHomeomorphSubtypeCoe hU).symm x:A)=x := by
  let s := U.openPartialHomeomorphSubtypeCoe hU
  have hx' : x∈s.target := by simpa only [s,Opens.openPartialHomeomorphSubtypeCoe_target] using (show x∈(U:Set A) from hx)
  exact s.right_inv hx'

/-- The actual partial inverse to open inclusion, on the true
source and using its native submanifold atlas. -/
theorem book_open_chart_inverse_subtype_smooth (U : Opens A) (hU : Nonempty U) :
    ContMDiffOn IA IA ∞ (U.openPartialHomeomorphSubtypeCoe hU).symm U := by
  let s := U.openPartialHomeomorphSubtypeCoe hU
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  apply (ContMDiffAt.subtypeVal_comp_iff U s.symm x).mp
  apply contMDiffAt_id.congr_of_eventuallyEq
  filter_upwards [U.2.mem_nhds hx] with y hy
  exact book_open_chart_inverse_subtype_apply U hU y hy

theorem book_open_chart_contMDiffOn_trans
    (e : OpenPartialHomeomorph A B) (f : OpenPartialHomeomorph B C)
    (he : ContMDiffOn IA IB ∞ e e.source) (hf : ContMDiffOn IB IC ∞ f f.source) :
    ContMDiffOn IA IC ∞ (e.trans f) (e.trans f).source := by
  intro x hx
  rw [OpenPartialHomeomorph.trans_source] at hx
  exact ((hf.contMDiffAt (f.open_source.mem_nhds hx.2)).comp x
    (he.contMDiffAt (e.open_source.mem_nhds hx.1))).contMDiffWithinAt

theorem book_open_chart_contMDiffOn_embedding [Nonempty A]
    (g : A→B) (hg : IsOpenEmbedding g) (h : ContMDiff IA IB ∞ g) :
    ContMDiffOn IA IB ∞ (hg.toOpenPartialHomeomorph g) (hg.toOpenPartialHomeomorph g).source :=
  h.contMDiffOn

#print axioms book_open_chart_inverse_subtype_apply
#print axioms book_open_chart_inverse_subtype_smooth
#print axioms book_open_chart_contMDiffOn_trans
#print axioms book_open_chart_contMDiffOn_embedding
end CannasHarness.Smooth.Ch30BookCircle
