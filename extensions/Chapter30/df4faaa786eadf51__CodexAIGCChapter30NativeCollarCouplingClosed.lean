import CannasHarness.CodexAIGCChapter30NativeDeRhamDifferential

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000

noncomputable section
open scoped ContDiff Manifold Topology
open Set TopologicalSpace
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30CartanPrincipal

namespace CannasHarness.Smooth.Ch30NativeMoser

section ClosedCriteria

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

/-- Chartwise closedness implies zero actual native exterior derivative. -/
theorem nativeForm_exteriorDerivative_zero_of_closed {k : ℕ}
    (A : Form E M k) (hA : A.IsClosed) : A.exteriorDerivative = 0 := by
  funext p
  let e := chartAt E p
  have hy : e p ∈ e.target := e.map_source (mem_chart_source E p)
  change (extDerivWithin (Form.inChart A p) e.target (e p)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p) = _
  rw [hA p (e p) hy]
  rfl

/-- Its converse for a genuinely smooth form in all original chart targets. -/
theorem nativeForm_closed_of_exteriorDerivative_zero
    [IsManifold 𝓘(ℝ,E) ∞ M] {k : ℕ} (A : Form E M k) (hA : A.IsSmooth)
    (hd : A.exteriorDerivative = 0) : A.IsClosed := by
  intro p y hy
  rw [← nativeExteriorDerivative_inChart A hA p hy,hd,nativeInChart_zero]
  rfl
end ClosedCriteria

end CannasHarness.Smooth.Ch30NativeMoser
#print axioms CannasHarness.Smooth.Ch30NativeMoser.nativeForm_exteriorDerivative_zero_of_closed
#print axioms CannasHarness.Smooth.Ch30NativeMoser.nativeForm_closed_of_exteriorDerivative_zero
