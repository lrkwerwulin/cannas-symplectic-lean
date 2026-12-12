import CannasHarness.CodexAIGCChapter30NativeDeRhamDifferential
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
namespace CannasHarness.Smooth.Ch30Chern

variable {E B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] {k : ℕ}

abbrev ChartDifferentiableAt (A : Form E B k) (x : B) : Prop :=
  DifferentiableAt ℝ (Form.inChart A x) (chartAt E x x)


private theorem inChart_add (A H : Form E B k) (x : B) :
    Form.inChart (A + H) x = Form.inChart A x + Form.inChart H x := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem exteriorDerivative_add_at (A H : Form E B k) (x : B)
    (hA : ChartDifferentiableAt A x) (hH : ChartDifferentiableAt H x) :
    Form.exteriorDerivative (A + H) x =
      Form.exteriorDerivative A x + Form.exteriorDerivative H x := by
  let e := chartAt E x
  have ht : e x ∈ e.target := e.map_source (mem_chart_source E x)
  change (extDerivWithin (Form.inChart (A + H) x) e.target (e x)).compContinuousLinearMap _ = _
  rw [inChart_add, extDerivWithin_add (e.open_target.uniqueDiffWithinAt ht)
    hA.differentiableWithinAt hH.differentiableWithinAt]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

end CannasHarness.Smooth.Ch30Chern
