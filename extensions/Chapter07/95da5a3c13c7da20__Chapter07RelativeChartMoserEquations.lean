import CannasHarness.Chapter07ActualRelativeMoserFlow
import CannasHarness.Chapter07PencilChartEquations
import CannasHarness.Chapter06NativePullbackCalculus
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch07RelativeChartMoserEquations
open Ch16BanyagaPencil Ch07TwoFormVariation Ch07PencilChartEquations
open Ch07RelativeInverseContraction Ch07NativePencilOpen Ch07TwoFormNondegenerateOpen
open Ch10GrayNativeContactCoordinates Ch10GrayNativeAtlasRepair Ch06PullbackCalculus
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Literal negative contraction in actual ORIGINAL preferred-chart
coefficients for the canonical native inverse field. No globally
nondegenerate pencil or globally smooth primitive is assumed. -/
theorem chart_negative_contraction (w₀ w₁ : SymplecticForm E M) (α : Form E M 1)
    (p : M) (t : ℝ) (y : E) (hy : y∈(chartAt E p).target)
    (hnd : pointNondegenerate (pencil w₀ w₁ t) ((chartAt E p).symm y)) (v : E) :
    twoToBilin (chartPencil w₀ w₁ p (t,y))
      (Ch07RelativeMoserFieldSmooth.chartField w₀ w₁ α p (t,y)) v=-chartCovector α p y v := by
  have hc : radicalZero ((pencil w₀ w₁ t).inChart p y) :=
    (chart_pointNondegenerate_iff _ p y hy).mpr hnd
  have hinv := contraction_invertible w₀ p ((pencil w₀ w₁ t).inChart p y) hc
  have hEq := hinv.self_apply_inverse (-(α.inChart p y))
  rw [twoToBilin_apply,chartCovector,unbundleOne_apply]
  exact congrArg (fun a : E [⋀^Fin 1]→L[ℝ]ℝ=>a ![v]) hEq

/-- At the actual destination chart CENTER, local native
d(alpha)=omega1-omega0 gives the exact positive time derivative
needed for Moser cancellation. This uses the real native exterior
fibre, not a globally assumed chart derivative/exactness witness. -/
theorem chart_time_exact_at_center (w₀ w₁ : SymplecticForm E M) (α : Form E M 1)
    (V : Set M) (hV : IsOpen V) (hα : Form.IsSmoothOn α V)
    (hd : ∀ q∈V,α.exteriorDerivative q=(w₁.form-w₀.form) q)
    (p : M) (hp : p∈V) (t : ℝ) (a b : E) :
    fderiv ℝ (fun q : ℝ×E=>twoToBilin (chartPencil w₀ w₁ p q))
      (t,chartAt E p p) (1,0) a b =
      fderiv ℝ (chartCovector α p) (chartAt E p p) a b-
        fderiv ℝ (chartCovector α p) (chartAt E p p) b a := by
  have h := chartCovector_exterior_eval_base hV α hα p hp a b
  unfold dCoordinate at h
  change fderiv ℝ (chartCovector α p) (chartAt E p p) a b-
      fderiv ℝ (chartCovector α p) (chartAt E p p) b a=
    (show E [⋀^Fin 2]→L[ℝ]ℝ from α.exteriorDerivative p) ![a,b] at h
  have hh := h.trans (congrArg (fun A : E [⋀^Fin 2]→L[ℝ]ℝ=>A ![a,b]) (hd p hp))
  rw [chartPencil_time w₀ w₁ p t ((chartAt E p).map_source (mem_chart_source E p)),
    twoToBilin_apply,twoToBilin_apply,inChart_base,inChart_base]
  exact hh.symm

#print axioms chart_negative_contraction
#print axioms chart_time_exact_at_center
end CannasHarness.Smooth.Ch07RelativeChartMoserEquations
