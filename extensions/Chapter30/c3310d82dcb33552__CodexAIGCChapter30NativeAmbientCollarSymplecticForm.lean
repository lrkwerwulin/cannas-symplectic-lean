import CannasHarness.CodexAIGCChapter30NativeDeRhamDifferential

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option maxSynthPendingDepth 10

noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Function TopologicalSpace
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30CartanPrincipal

namespace CannasHarness.Smooth.Ch30NativeMoser
section ChartClosed

variable {L E A M : Type*}
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace A] [ChartedSpace L A] [IsManifold 𝓘(ℝ,L) ∞ A]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Closed pullback checked in the actual coordinate extDerivWithin
definition, at every point of every real source chart. -/
theorem nativeCollarForm_pullback_isClosed {k : ℕ}
    (α : Form E M k) (hα : α.IsSmooth) (hc : α.IsClosed)
    (f : A → M) (hf : ContMDiff 𝓘(ℝ,L) 𝓘(ℝ,E) ∞ f) :
    (Form.pullback (E := L) f α).IsClosed := by
  intro p y hy
  let q := f ((chartAt L p).symm y)
  have hB : f ((chartAt L p).symm y) ∈ (chartAt E q).source :=
    mem_chart_source E q
  have hD := nativeChart_pullback_extDeriv α hα
    (hf.contMDiffOn (s := (Set.univ : Set A))) isOpen_univ hy (Set.mem_univ _) hB
  have ht : nativeChartMap f p q y ∈ (chartAt E q).target :=
    (chartAt E q).map_source hB
  change extDerivWithin (Form.inChart (Form.pullback (E := L) f α) p)
    (chartAt L p).target y = 0
  rw [hD,hc q _ ht]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

end ChartClosed

end CannasHarness.Smooth.Ch30NativeMoser
#print axioms CannasHarness.Smooth.Ch30NativeMoser.nativeCollarForm_pullback_isClosed
