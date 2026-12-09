import CannasHarness.BookMetricChartCoefficients
import CannasHarness.BookCayleyTangentCharts
import CannasHarness.BookPolarPairingOperator
import CannasHarness.BookPolarVariableMetric

/-! # Actual polar data in the native manifold charts
Cannas Proposition 12.6. This reads genuine metric and symplectic
coefficient fields in an arbitrary normed manifold model, using a fixed
Euclidean linear identification. The variable-metric polar formula is
then smooth in each such chart. Global naturality and the final original
theorem are separate. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.BookPolarManifoldCharts

open BookCayleyTangentCharts BookMetricChartCoefficients BookTwoFormLinearClassification
  BookSymplecticLocalGauge BookPolarPairingOperator BookPolarSquareIFT BookPolarRootSmooth
  BookPolarFixedMetric BookPolarVariableMetric

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)

abbrev Hilbert (E : Type*) [AddCommGroup E] [Module ℝ E] :=
  EuclideanSpace ℝ (Fin (finrank ℝ E))

def modelEquiv : E ≃L[ℝ] Hilbert E :=
  ((Module.finBasis ℝ E).equivFun.trans
    (WithLp.linearEquiv 2 ℝ (Fin (finrank ℝ E) → ℝ)).symm).toContinuousLinearEquiv

/-- An exact tangent-space coordinate equivalence, with the manifold
inverse derivative and the fixed Euclidean Hilbert identification. -/
def inverseChartHilbert (p : M) (y : E) (hy : y ∈ (chartAt E p).target) :
    Hilbert E ≃L[ℝ] E :=
  (modelEquiv (E := E)).symm.trans (chartDerivativeEquiv p y hy).symm

theorem inverseChartHilbert_apply (p : M) (y : E) (hy : y ∈ (chartAt E p).target)
    (u : Hilbert E) :
    inverseChartHilbert p y hy u =
      mfderiv IE IE (chartAt E p).symm y ((modelEquiv (E := E)).symm u) := by
  let e := chartAt E p
  let S (z : E) : E →L[ℝ] E := mfderiv IE IE e.symm z
  let u' := (modelEquiv (E := E)).symm u
  have h₁ : inverseChartHilbert p y hy u = S (e (e.symm y)) u' := rfl
  exact h₁.trans (congrArg (fun z => S z u') (e.right_inv hy))

/-- Exact chart metric pairing, in the fixed Euclidean basis model. -/
def chartMetricBilin (g : SmoothRiemannianMetric E M) (p : M) (y : E) :
    LinearMap.BilinForm ℝ (Hilbert E) :=
  let e := chartAt E p
  let D : E →L[ℝ] E := mfderiv IE IE e.symm y
  let S : Hilbert E →L[ℝ] E :=
    D.comp (modelEquiv (E := E)).symm.toContinuousLinearMap
  ((g.metric (e.symm y)).bilinear.compl₁₂ S.toLinearMap S.toLinearMap)

def chartSymplBilin (w : SymplecticForm E M) (p : M) (y : E) :
    LinearMap.BilinForm ℝ (Hilbert E) :=
  let S : Hilbert E →ₗ[ℝ] E := (modelEquiv (E := E)).symm.toLinearEquiv.toLinearMap
  (asBilinear (Form.inChart w.form p y)).compl₁₂ S S

theorem chartMetricBilin_pair (g : SmoothRiemannianMetric E M) (p : M) (y : E)
    (hy : y ∈ (chartAt E p).target) (u v : Hilbert E) :
    chartMetricBilin g p y u v =
      (g.metric ((chartAt E p).symm y)).bilinear
        (inverseChartHilbert p y hy u) (inverseChartHilbert p y hy v) := by
  rw [inverseChartHilbert_apply p y hy u,inverseChartHilbert_apply p y hy v]
  rfl

theorem chartSymplBilin_pair (w : SymplecticForm E M) (p : M) (y : E)
    (hy : y ∈ (chartAt E p).target) (u v : Hilbert E) :
    chartSymplBilin w p y u v =
      Form.eval₂ w.form ((chartAt E p).symm y)
        (inverseChartHilbert p y hy u) (inverseChartHilbert p y hy v) := by
  rw [inverseChartHilbert_apply p y hy u,inverseChartHilbert_apply p y hy v]
  let u' := (modelEquiv (E := E)).symm u
  let v' := (modelEquiv (E := E)).symm v
  change asBilinear (Form.inChart w.form p y) u' v' = _
  rw [asBilinear_apply]
  let e := chartAt E p
  let D : E →L[ℝ] E := mfderiv IE IE e.symm y
  let wq : TwoForm E := w.form (e.symm y)
  change (wq.compContinuousLinearMap D) ![u',v'] = wq ![D u',D v']
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

def chartG (g : SmoothRiemannianMetric E M) (p : M) (y : E) : Op (Hilbert E) :=
  operatorOfBilinear (chartMetricBilin g p y)

def chartW (w : SymplecticForm E M) (p : M) (y : E) : Op (Hilbert E) :=
  operatorOfBilinear (chartSymplBilin w p y)

theorem chartG_positive (g : SmoothRiemannianMetric E M) (p : M) {y : E}
    (hy : y ∈ (chartAt E p).target) : SymmetricPositive (chartG g p y) := by
  let q := (chartAt E p).symm y
  let S := inverseChartHilbert p y hy
  have h (u v) : inner ℝ (chartG g p y u) v = (g.metric q).bilinear (S u) (S v) :=
    (operatorOfBilinear_pair (chartMetricBilin g p y) u v).trans (chartMetricBilin_pair g p y hy u v)
  constructor
  · intro u v
    rw [real_inner_comm (chartG g p y v) u,h,h]
    exact (g.metric q).symmetric _ _
  · intro u hu
    rw [h]
    exact (g.metric q).positive _ (fun hz => hu (S.injective (hz.trans S.map_zero.symm)))

theorem chartW_skew_and_injective (w : SymplecticForm E M) (p : M) {y : E}
    (hy : y ∈ (chartAt E p).target) : SkewOp (chartW w p y) ∧ Function.Injective (chartW w p y) := by
  let q := (chartAt E p).symm y
  let S := inverseChartHilbert p y hy
  have h (u v) : chartSymplBilin w p y u v = Form.eval₂ w.form q (S u) (S v) :=
    chartSymplBilin_pair w p y hy u v
  constructor
  · intro u v
    change inner ℝ (operatorOfBilinear (chartSymplBilin w p y) u) v =
      -inner ℝ u (operatorOfBilinear (chartSymplBilin w p y) v)
    rw [real_inner_comm (operatorOfBilinear (chartSymplBilin w p y) v) u,
      operatorOfBilinear_pair,operatorOfBilinear_pair,h,h]
    exact twoForm_swap (show TwoForm E from w.form q) (S v) (S u)
  · apply operatorOfBilinear_injective
    intro u hu
    have hSu : (S u : E) = 0 := w.isSymplectic.2.2 q (S u) (fun v => by
      have hv := hu (S.symm v)
      rw [h,S.apply_symm_apply] at hv
      exact hv)
    exact S.injective (hSu.trans S.map_zero.symm)

theorem chartW_smooth (w : SymplecticForm E M) (p : M) :
    ContDiffOn ℝ ∞ (chartW w p) (chartAt E p).target := by
  apply operatorOfBilinear_contDiffOn
  intro u v
  let a := (modelEquiv (E := E)).symm u
  let b := (modelEquiv (E := E)).symm v
  let f := ContinuousAlternatingMap.apply ℝ E ℝ ![a,b]
  have hs := f.contDiff.comp_contDiffOn (w.isSymplectic.1 p)
  refine hs.congr ?_
  intro y _
  change asBilinear (Form.inChart w.form p y) a b = _
  exact asBilinear_apply _ _ _

variable [T2Space M]

theorem chartG_smooth (g : SmoothRiemannianMetric E M) (p : M) :
    ContDiffOn ℝ ∞ (chartG g p) (chartAt E p).target := by
  apply operatorOfBilinear_contDiffOn
  intro u v
  exact metricChartEval_smooth g p ((modelEquiv (E := E)).symm u) ((modelEquiv (E := E)).symm v)

/-- Actual native chart polar field, fully smooth in the real coordinate. -/
theorem chartPolar_smooth (w : SymplecticForm E M) (g : SmoothRiemannianMetric E M) (p : M) :
    ContDiffOn ℝ ∞ (fun y => metricPolarJ (chartG g p y) (chartW w p y)) (chartAt E p).target :=
  metricPolarJ_contDiffOn (chartG_smooth g p) (chartW_smooth w p)
    (fun _ hy => chartG_positive g p hy)
    (fun _ hy => (chartW_skew_and_injective w p hy).1) (fun _ hy => (chartW_skew_and_injective w p hy).2)

end CannasHarness.Smooth.BookPolarManifoldCharts
