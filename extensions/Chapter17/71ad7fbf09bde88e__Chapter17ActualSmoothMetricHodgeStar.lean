import CannasHarness.Chapter17ActualVariableMetricHodgeStar
import CannasHarness.Chapter29LiteralBookSphereScalarInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smoothness of the actual star for a smoothly varying positive
real metric in one fixed positively oriented coordinate chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2200000

noncomputable section
open Function Set
open scoped BigOperators ContDiff Matrix

namespace CannasHarness.Ch17HodgeStar
open Ch17ScalarHodge
open Chapter29LiteralBookSphereScalarInverse

variable {d k l : ℕ}
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Polynomial determinant of bona fide smooth coordinate matrix
entries, avoiding any matrix-norm choice. -/
theorem coordinateMatrix_det_contDiffOn (U : Set X) (A : X → RealMetricMatrix d)
    (hA : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => A x i j) U) :
    ContDiffOn ℝ ∞ (fun x => (A x).det) U := by
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro σ _
  exact contDiffOn_const.mul (contDiffOn_prod fun j _ => hA (σ j) j)

theorem coordinateMatrix_adjugate_entry_contDiffOn (U : Set X) (A : X → RealMetricMatrix d)
    (hA : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => A x i j) U) (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun x => (A x).adjugate i j) U := by
  simp only [Matrix.adjugate_apply]
  apply coordinateMatrix_det_contDiffOn
  intro a b
  by_cases ha : a=j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiffOn_const
  · simpa only [Matrix.updateRow_ne ha] using hA a b

theorem coordinateMatrix_inverse_entry_contDiffOn (U : Set X) (A : X → RealMetricMatrix d)
    (hA : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => A x i j) U)
    (hn : ∀ x ∈ U, (A x).det ≠ 0) (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun x => (A x)⁻¹ i j) U := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact ((coordinateMatrix_det_contDiffOn U A hA).inv hn).mul
    (coordinateMatrix_adjugate_entry_contDiffOn U A hA i j)

theorem coordinateWedge_on_matrix_frame (A : RealMetricMatrix d) (s t : CoordSubset d k) :
    coordinateWedge s (hodgeRowAction A ∘ orderedCoordFrame t) =
      (A.submatrix (orderedCoordIndex t) (orderedCoordIndex s)).det := by
  rw [coordinateWedge,ContinuousAlternatingMap.compContinuousLinearMap_apply,allDegreeDet_eval]
  congr 1
  ext i j
  change (coordRead s (hodgeRowAction A (euclideanAxis (orderedCoordIndex t i)))) j =
    A (orderedCoordIndex t i) (orderedCoordIndex s j)
  rw [hodgeRowAction_axis,coordRead,ContinuousLinearMap.pi_apply,ContinuousLinearMap.proj_apply]

/-- Pullback of an actual smooth alternating field along a smoothly
varying genuine matrix, even if the matrix becomes singular. -/
theorem hodgeRowPull_contDiffOn (U : Set X) (A : X → RealMetricMatrix d)
    (α : X → CoordAlt d k)
    (hA : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => A x i j) U)
    (hα : ContDiffOn ℝ ∞ α U) :
    ContDiffOn ℝ ∞ (fun x => hodgeRowPull (A x) k (α x)) U := by
  have hcoeff (t : CoordSubset d k) :
      ContDiffOn ℝ ∞ (fun x => hodgeRowPull (A x) k (α x) (orderedCoordFrame t)) U := by
    have he : (fun x => hodgeRowPull (A x) k (α x) (orderedCoordFrame t)) =
        fun x => ∑ s : CoordSubset d k, α x (orderedCoordFrame s) *
          ((A x).submatrix (orderedCoordIndex t) (orderedCoordIndex s)).det := by
      funext x
      rw [hodgeRowPull_eval]
      conv_lhs => rw [← coordinateWedge_basis_expansion (α x)]
      rw [ContinuousAlternatingMap.sum_apply]
      apply Finset.sum_congr rfl
      intro s _
      rw [ContinuousAlternatingMap.smul_apply,smul_eq_mul,coordinateWedge_on_matrix_frame]
    rw [he]
    apply ContDiffOn.sum
    intro s _
    have hs : ContDiffOn ℝ ∞ (fun x => α x (orderedCoordFrame s)) U :=
      (ContinuousAlternatingMap.apply ℝ (CoordSpace d) ℝ (orderedCoordFrame s)).contDiff.comp_contDiffOn hα
    exact hs.mul (coordinateMatrix_det_contDiffOn U
      (fun x => (A x).submatrix (orderedCoordIndex t) (orderedCoordIndex s))
      (fun i j => hA (orderedCoordIndex t i) (orderedCoordIndex s j)))
  have hexp : (fun x => hodgeRowPull (A x) k (α x)) =
      fun x => ∑ s : CoordSubset d k,
        (hodgeRowPull (A x) k (α x) (orderedCoordFrame s)) • coordinateWedge s := by
    funext x
    exact (coordinateWedge_basis_expansion (hodgeRowPull (A x) k (α x))).symm
  rw [hexp]
  exact ContDiffOn.sum fun t _ => (hcoeff t).smul_const (coordinateWedge t)

theorem coordinateMetricVolumeDensity_contDiffOn (U : Set X) (G : X → RealMetricMatrix d)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hP : ∀ x ∈ U, PositiveCoordinateMetric (G x)) :
    ContDiffOn ℝ ∞ (fun x => Real.sqrt (G x).det) U := by
  intro x hx
  exact (literal_positive_sqrt_contDiffAt (G x).det
    (coordinateMetric_det_positive (G x) (hP x hx))).comp_contDiffWithinAt x
      (coordinateMatrix_det_contDiffOn U G hG x hx)

/-- Smooth coordinate forms remain smooth after applying the
true star of the actual varying positive metric in this chart. -/
theorem coordinateMetricStar_contDiffOn (U : Set X) (G : X → RealMetricMatrix d)
    (α : X → CoordAlt d k) (h : k+l=d)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hP : ∀ x ∈ U, PositiveCoordinateMetric (G x)) (hα : ContDiffOn ℝ ∞ α U) :
    ContDiffOn ℝ ∞ (fun x => coordinateMetricStar h (G x) (α x)) U := by
  have hinv : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => (G x)⁻¹ i j) U :=
    coordinateMatrix_inverse_entry_contDiffOn U G hG
      (fun x hx => (coordinateMetric_det_positive (G x) (hP x hx)).ne')
  have hs := (coordinateHodgeStar h).contDiff.comp_contDiffOn
    (hodgeRowPull_contDiffOn U (fun x => (G x)⁻¹) α hinv hα)
  exact (coordinateMetricVolumeDensity_contDiffOn U G hG hP).smul hs

#print axioms coordinateMatrix_det_contDiffOn
#print axioms coordinateMatrix_adjugate_entry_contDiffOn
#print axioms coordinateMatrix_inverse_entry_contDiffOn
#print axioms coordinateWedge_on_matrix_frame
#print axioms hodgeRowPull_contDiffOn
#print axioms coordinateMetricVolumeDensity_contDiffOn
#print axioms coordinateMetricStar_contDiffOn
end CannasHarness.Ch17HodgeStar
