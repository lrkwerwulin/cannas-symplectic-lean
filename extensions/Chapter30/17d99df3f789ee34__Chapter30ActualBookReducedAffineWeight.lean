import CannasHarness.Chapter30ActualLiouvilleArcJacobian
import Mathlib.Topology.Instances.Matrix

/-! Measurability of the actual affine reduced Liouville
coefficient; this is deduced from the real smooth forms
rather than assuming some measurable choice of reduced data. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 21000000
noncomputable section
open Set MeasureTheory Topology Manifold Matrix
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle

variable {n : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (RealCoordinates (2*n)) B]
local notation "E" => RealCoordinates (2*n)

def bookReducedAffineChartCoefficient (omega β : Form E B 2) (b : B) (q : E×ℝ) : ℝ :=
  Real.sqrt (bookLiouvilleSkew (bookLiouvilleStandardBasis n)
    (Form.inChart omega b q.1-q.2 • Form.inChart β b q.1)).det

/-- Extend the literal nonnegative coefficient by zero outside
the true original native base chart, without any chosen
extensions of the reduced smooth tensor fields. -/
def bookReducedAffineClockWeight (omega β : Form E B 2) (b : B) (k : ℝ) (q : E×ℝ) :
    ℝ≥0∞ := by
  classical
  exact if q.1∈(chartAt E b).target then
    ENNReal.ofReal (|k| * bookReducedAffineChartCoefficient (n:=n) omega β b q) else 0

theorem book_reduced_affine_clock_weight_apply (omega β : Form E B 2) (b : B) (k : ℝ) (q : E×ℝ)
    (hq : q.1∈(chartAt E b).target) :
    bookReducedAffineClockWeight (n:=n) omega β b k q =
      ENNReal.ofReal (|k| * bookReducedAffineChartCoefficient (n:=n) omega β b q) := by
  simp [bookReducedAffineClockWeight,hq]

theorem book_reduced_affine_chart_coefficient_continuous_on
    (omega β : Form E B 2) (hω : omega.IsSmooth) (hβ : β.IsSmooth) (b : B) :
    ContinuousOn (bookReducedAffineChartCoefficient (n:=n) omega β b)
      ((chartAt E b).target×ˢ(univ:Set ℝ)) := by
  let S : Set (E×ℝ) := (chartAt E b).target×ˢ(univ:Set ℝ)
  let A : E×ℝ→E [⋀^Fin 2]→L[ℝ] ℝ := fun q =>
    Form.inChart omega b q.1-q.2 • Form.inChart β b q.1
  have hMaps : MapsTo (Prod.fst : E×ℝ→E) S (chartAt E b).target :=
    fun _ h => h.1
  have hO : ContinuousOn (fun q : E×ℝ => Form.inChart omega b q.1) S :=
    (hω b).continuousOn.comp continuous_fst.continuousOn hMaps
  have hB : ContinuousOn (fun q : E×ℝ => Form.inChart β b q.1) S :=
    (hβ b).continuousOn.comp continuous_fst.continuousOn hMaps
  have hA : ContinuousOn A S := hO.sub (continuous_snd.continuousOn.smul hB)
  have hSkew : Continuous (bookLiouvilleSkew (bookLiouvilleStandardBasis n)) := by
    apply continuous_matrix
    intro i j
    exact continuous_eval_const _
  have hM : ContinuousOn (fun q => (bookLiouvilleSkew (bookLiouvilleStandardBasis n) (A q)).det) S :=
    (continuous_id.matrix_det.comp hSkew).comp_continuousOn hA
  exact Real.continuous_sqrt.comp_continuousOn hM

theorem book_reduced_affine_clock_weight_measurable
    (omega β : Form E B 2) (hω : omega.IsSmooth) (hβ : β.IsSmooth) (b : B) (k : ℝ) :
    Measurable (bookReducedAffineClockWeight (n:=n) omega β b k) := by
  classical
  let S : Set (E×ℝ) := (chartAt E b).target×ˢ(univ:Set ℝ)
  let r : E×ℝ→ℝ≥0∞ := fun q =>
    ENNReal.ofReal (|k| * bookReducedAffineChartCoefficient (n:=n) omega β b q)
  have hS : MeasurableSet S := (chartAt E b).open_target.measurableSet.prod MeasurableSet.univ
  have hr : ContinuousOn r S := ENNReal.continuous_ofReal.comp_continuousOn
    (continuous_const.continuousOn.mul (book_reduced_affine_chart_coefficient_continuous_on
      (n:=n) omega β hω hβ b))
  have h : Measurable (S.piecewise r (fun _ => 0)) :=
    hr.measurable_piecewise continuousOn_const hS
  have he : S.piecewise r (fun _ => 0)=bookReducedAffineClockWeight (n:=n) omega β b k := by
    funext q
    simp only [S,bookReducedAffineClockWeight,piecewise,mem_prod,mem_univ,and_true,r]
  exact he ▸ h

variable [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ B]

theorem book_reduced_affine_chart_coefficient_eq_liouville
    (omega β : Form E B 2) (b : B) (q : E×ℝ)
    (w : SymplecticForm E B) (hw : w.form=omega-q.2 • β) :
    bookReducedAffineChartCoefficient (n:=n) omega β b q=liouvilleDensity (n:=n) w b q.1 := by
  rw [book_liouville_density_standard_basis,hw]
  unfold bookReducedAffineChartCoefficient
  congr 2

#print axioms book_reduced_affine_clock_weight_apply
#print axioms book_reduced_affine_chart_coefficient_continuous_on
#print axioms book_reduced_affine_clock_weight_measurable
#print axioms book_reduced_affine_chart_coefficient_eq_liouville
end CannasHarness.Smooth.Ch30BookCircle
