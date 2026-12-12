import CannasHarness.Chapter13NativeMetricOperator
import CannasHarness.Chapter13RawTwoFormPairing
import CannasHarness.Chapter13VariableMetricPolar

/-! # Native smooth polar representatives of an almost symplectic form
Scoped adaptation/reproof of available chart calculations. Closedness is
not required; nondegeneracy is the original native radical condition. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch13AlmostSymplecticCharts
open Ch13NativeMetricOperator Ch13RawTwoFormPairing Ch13PairingOperator
  Ch13PolarOperatorRoot Ch13FixedPolar Ch13VariableMetricPolar
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
def chartSymplBilin (w : Form E M 2) (p : M) (y : E) :
    LinearMap.BilinForm ℝ (Hilbert E) :=
  let S : Hilbert E →ₗ[ℝ] E := (modelEquiv (E := E)).symm.toLinearEquiv.toLinearMap
  (asBilinear (Form.inChart w p y)).compl₁₂ S S

omit [T2Space M] in
theorem chartSymplBilin_pair (w : Form E M 2) (p : M) (y : E)
    (hy : y ∈ (chartAt E p).target) (u v : Hilbert E) :
    chartSymplBilin w p y u v =
      Form.eval₂ w ((chartAt E p).symm y)
        (inverseChartHilbert p y hy u) (inverseChartHilbert p y hy v) := by
  rw [inverseChartHilbert_apply p y hy u,inverseChartHilbert_apply p y hy v]
  let u' := (modelEquiv (E := E)).symm u
  let v' := (modelEquiv (E := E)).symm v
  change asBilinear (Form.inChart w p y) u' v' = _
  rw [asBilinear_apply]
  let e := chartAt E p
  let D : E →L[ℝ] E := mfderiv IE IE e.symm y
  let wq : TwoForm E := w (e.symm y)
  change (wq.compContinuousLinearMap D) ![u',v'] = wq ![D u',D v']
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

def chartW (w : Form E M 2) (p : M) (y : E) : Op (Hilbert E) :=
  operatorOfBilinear (chartSymplBilin w p y)

omit [T2Space M] in
theorem chartW_skew_and_injective (w : Form E M 2) (hN : w.IsNondegenerate) (p : M) {y : E}
    (hy : y ∈ (chartAt E p).target) : SkewOp (chartW w p y) ∧ Function.Injective (chartW w p y) := by
  let q := (chartAt E p).symm y
  let S := inverseChartHilbert p y hy
  have h (u v) : chartSymplBilin w p y u v = Form.eval₂ w q (S u) (S v) :=
    chartSymplBilin_pair w p y hy u v
  constructor
  · intro u v
    change inner ℝ (operatorOfBilinear (chartSymplBilin w p y) u) v =
      -inner ℝ u (operatorOfBilinear (chartSymplBilin w p y) v)
    rw [real_inner_comm (operatorOfBilinear (chartSymplBilin w p y) v) u,
      operatorOfBilinear_pair,operatorOfBilinear_pair,h,h]
    exact twoForm_swap (show TwoForm E from w q) (S u) (S v)
  · apply operatorOfBilinear_injective
    intro u hu
    have hSu : (S u : E) = 0 := hN q (S u) (fun v => by
      have hv := hu (S.symm v)
      rw [h,S.apply_symm_apply] at hv
      exact hv)
    exact S.injective (hSu.trans S.map_zero.symm)

omit [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
theorem chartW_smooth (w : Form E M 2) (hw : w.IsSmooth) (p : M) :
    ContDiffOn ℝ ∞ (chartW w p) (chartAt E p).target := by
  apply operatorOfBilinear_contDiffOn
  intro u v
  let a := (modelEquiv (E := E)).symm u
  let b := (modelEquiv (E := E)).symm v
  let f := ContinuousAlternatingMap.apply ℝ E ℝ ![a,b]
  have hs := f.contDiff.comp_contDiffOn (hw p)
  refine hs.congr ?_
  intro y _
  change asBilinear (Form.inChart w p y) a b = _
  exact asBilinear_apply _ _ _

/-- Actual native chart polar field, fully smooth in the real coordinate. -/
theorem chartPolar_smooth (w : Form E M 2) (hw : w.IsSmooth) (hN : w.IsNondegenerate) (g : SmoothRiemannianMetric E M) (p : M) :
    ContDiffOn ℝ ∞ (fun y => metricPolarJ (chartG g p y) (chartW w p y)) (chartAt E p).target :=
  metricPolarJ_contDiffOn (chartG_smooth g p) (chartW_smooth w hw p)
    (fun _ hy => chartG_positive g p hy)
    (fun _ hy => (chartW_skew_and_injective w hN p hy).1) (fun _ hy => (chartW_skew_and_injective w hN p hy).2)


end CannasHarness.Smooth.Ch13AlmostSymplecticCharts
