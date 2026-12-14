import CannasHarness.Chapter17ActualMetricHodgePullback
import CannasHarness.Chapter17ActualSmoothMetricHodgeStar

/-! True local change of oriented smooth real coordinates. All
form pullbacks here use the actual Fréchet derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2300000

noncomputable section
open Function Set
open scoped ContDiff Matrix BigOperators

namespace CannasHarness.Ch17HodgeStar
open Ch17ScalarHodge

variable {d k l : ℕ}

/-- The rows are the actual coordinate derivatives on the ordered
real unit vectors. -/
def coordinateDerivativeRows (F : CoordSpace d → CoordSpace d) (x : CoordSpace d) :
    RealMetricMatrix d :=
  Matrix.of (fun i => fderiv ℝ F x (euclideanAxis i))

theorem coordinateDerivativeRows_is_actual (F : CoordSpace d → CoordSpace d) (x : CoordSpace d) :
    hodgeRowAction (coordinateDerivativeRows F x) = fderiv ℝ F x := by
  apply ContinuousLinearMap.coe_injective
  apply (Pi.basisFun ℝ (Fin d)).ext
  intro i
  change hodgeRowAction (coordinateDerivativeRows F x) ((Pi.basisFun ℝ (Fin d)) i) =
    fderiv ℝ F x ((Pi.basisFun ℝ (Fin d)) i)
  rw [Pi.basisFun_apply,← euclideanAxis_eq_single]
  exact hodgeRowAction_axis (coordinateDerivativeRows F x) i

theorem coordinateDerivativeRows_entry_contDiffOn (U : Set (CoordSpace d)) (hU : IsOpen U)
    (F : CoordSpace d → CoordSpace d) (hF : ContDiffOn ℝ ∞ F U) (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun x => coordinateDerivativeRows F x i j) U := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by simp)
  let E : (CoordSpace d →L[ℝ] CoordSpace d) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.apply ℝ (CoordSpace d) (euclideanAxis i))
  exact E.contDiff.comp_contDiffOn hD

def actualChartPullMetric (F : CoordSpace d → CoordSpace d)
    (G : CoordSpace d → RealMetricMatrix d) (x : CoordSpace d) : RealMetricMatrix d :=
  pulledCoordinateMetric (coordinateDerivativeRows F x) (G (F x))

/-- Literal chartwise covector pullback, not an assumed natural
operation on abstract cohomology or forms. -/
def actualChartPullForm (F : CoordSpace d → CoordSpace d)
    (α : CoordSpace d → CoordAlt d k) (x : CoordSpace d) : CoordAlt d k :=
  (α (F x)).compContinuousLinearMap (fderiv ℝ F x)

theorem actualChartPullForm_by_rows (F : CoordSpace d → CoordSpace d)
    (α : CoordSpace d → CoordAlt d k) (x : CoordSpace d) :
    actualChartPullForm F α x = hodgeRowPull (coordinateDerivativeRows F x) k (α (F x)) := by
  change (α (F x)).compContinuousLinearMap (fderiv ℝ F x) =
    (α (F x)).compContinuousLinearMap (hodgeRowAction (coordinateDerivativeRows F x))
  rw [coordinateDerivativeRows_is_actual]

theorem actualChartPullMetric_eval (F : CoordSpace d → CoordSpace d)
    (G : CoordSpace d → RealMetricMatrix d) (x a b : CoordSpace d) :
    a ⬝ᵥ (actualChartPullMetric F G x *ᵥ b) =
      fderiv ℝ F x a ⬝ᵥ (G (F x) *ᵥ fderiv ℝ F x b) := by
  rw [actualChartPullMetric,pulledCoordinateMetric_eval,coordinateDerivativeRows_is_actual]

private theorem matrix_product_entries_contDiffOn (U : Set (CoordSpace d))
    (A B : CoordSpace d → RealMetricMatrix d)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) U)
    (hb : ∀ i j, ContDiffOn ℝ ∞ (fun x => B x i j) U)
    (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun x => (A x * B x) i j) U := by
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun r _ => (ha i r).mul (hb r j)

theorem actualChartPullMetric_entry_contDiffOn (U V : Set (CoordSpace d)) (hU : IsOpen U)
    (F : CoordSpace d → CoordSpace d) (hF : ContDiffOn ℝ ∞ F U) (hm : MapsTo F U V)
    (G : CoordSpace d → RealMetricMatrix d)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) V) (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun x => actualChartPullMetric F G x i j) U := by
  let A := coordinateDerivativeRows F
  have ha : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => A x i j) U :=
    coordinateDerivativeRows_entry_contDiffOn U hU F hF
  have hb : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G (F x) i j) U :=
    fun i j => (hG i j).comp hF hm
  change ContDiffOn ℝ ∞ (fun x => (A x * G (F x) * (A x)ᵀ) i j) U
  exact matrix_product_entries_contDiffOn U (fun x => A x * G (F x)) (fun x => (A x)ᵀ)
    (matrix_product_entries_contDiffOn U A (fun x => G (F x)) ha hb)
    (fun a b => ha b a) i j

theorem actualChartPullForm_contDiffOn (U V : Set (CoordSpace d)) (hU : IsOpen U)
    (F : CoordSpace d → CoordSpace d) (hF : ContDiffOn ℝ ∞ F U) (hm : MapsTo F U V)
    (α : CoordSpace d → CoordAlt d k) (hα : ContDiffOn ℝ ∞ α V) :
    ContDiffOn ℝ ∞ (actualChartPullForm F α) U := by
  have hi : actualChartPullForm F α =
      fun x => hodgeRowPull (coordinateDerivativeRows F x) k (α (F x)) :=
    funext (actualChartPullForm_by_rows F α)
  rw [hi]
  exact hodgeRowPull_contDiffOn U (coordinateDerivativeRows F) (α ∘ F)
    (coordinateDerivativeRows_entry_contDiffOn U hU F hF) (hα.comp hF hm)

/-- Both directions are actual smooth maps on their stated open
chart domains, with the true positive coordinate Jacobian. -/
def PositiveSmoothOverlap (e : OpenPartialHomeomorph (CoordSpace d) (CoordSpace d)) : Prop :=
  ContDiffOn ℝ ∞ (fun x => e x) e.source ∧
    ContDiffOn ℝ ∞ (fun y => e.symm y) e.target ∧
      ∀ x ∈ e.source, 0 < (coordinateDerivativeRows e x).det

theorem actualChartPullVolume_overlap
    (e : OpenPartialHomeomorph (CoordSpace d) (CoordSpace d)) (he : PositiveSmoothOverlap e)
    (G : CoordSpace d → RealMetricMatrix d) (x : CoordSpace d) (hx : x ∈ e.source) :
    actualChartPullForm e (fun y => actualCoordinateMetricVolume (G y)) x =
      actualCoordinateMetricVolume (actualChartPullMetric e G x) := by
  rw [actualChartPullForm_by_rows,actualChartPullMetric]
  exact hodgeRowPull_coordinate_metric_volume (coordinateDerivativeRows e x) (G (e x)) (he.2.2 x hx)

theorem coordinateMetricStar_actual_overlap (h : k+l=d)
    (e : OpenPartialHomeomorph (CoordSpace d) (CoordSpace d)) (he : PositiveSmoothOverlap e)
    (G : CoordSpace d → RealMetricMatrix d) (hG : ∀ y ∈ e.target, PositiveCoordinateMetric (G y))
    (α : CoordSpace d → CoordAlt d k) (x : CoordSpace d) (hx : x ∈ e.source) :
    actualChartPullForm e (fun y => coordinateMetricStar h (G y) (α y)) x =
      coordinateMetricStar h (actualChartPullMetric e G x) (actualChartPullForm e α x) := by
  rw [actualChartPullForm_by_rows,actualChartPullMetric,actualChartPullForm_by_rows]
  exact coordinateMetricStar_pull h (coordinateDerivativeRows e x) (G (e x)) (he.2.2 x hx)
    (hG (e x) (e.map_source hx)) (α (e x))

theorem coordinateMetricStar_actual_overlap_smooth (h : k+l=d)
    (e : OpenPartialHomeomorph (CoordSpace d) (CoordSpace d)) (he : PositiveSmoothOverlap e)
    (G : CoordSpace d → RealMetricMatrix d)
    (hG : ∀ y ∈ e.target, PositiveCoordinateMetric (G y))
    (hGs : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) e.target)
    (α : CoordSpace d → CoordAlt d k) (hα : ContDiffOn ℝ ∞ α e.target) :
    ContDiffOn ℝ ∞ (fun x => coordinateMetricStar h
      (actualChartPullMetric e G x) (actualChartPullForm e α x)) e.source := by
  have hm : MapsTo (fun x => e x) e.source e.target := fun _ hx => e.map_source hx
  exact coordinateMetricStar_contDiffOn e.source (actualChartPullMetric e G)
    (actualChartPullForm e α) h
    (actualChartPullMetric_entry_contDiffOn e.source e.target e.open_source e he.1 hm G hGs)
    (fun x hx => pulledCoordinateMetric_positive (coordinateDerivativeRows e x) (G (e x))
      (he.2.2 x hx).ne' (hG (e x) (e.map_source hx)))
    (actualChartPullForm_contDiffOn e.source e.target e.open_source e he.1 hm α hα)

#print axioms coordinateDerivativeRows_is_actual
#print axioms coordinateDerivativeRows_entry_contDiffOn
#print axioms actualChartPullForm_by_rows
#print axioms actualChartPullMetric_eval
#print axioms actualChartPullMetric_entry_contDiffOn
#print axioms actualChartPullForm_contDiffOn
#print axioms actualChartPullVolume_overlap
#print axioms coordinateMetricStar_actual_overlap
#print axioms coordinateMetricStar_actual_overlap_smooth
end CannasHarness.Ch17HodgeStar
