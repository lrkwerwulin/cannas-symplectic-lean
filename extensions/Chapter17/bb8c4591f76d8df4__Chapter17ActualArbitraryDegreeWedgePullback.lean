import CannasHarness.Chapter17ActualArbitraryDegreeCoordinateWedge
import CannasHarness.Chapter17ActualHodgeSmoothChartOverlap

/-! Actual arbitrary-degree exterior products and genuine slot
pullback under real coordinate derivative. The old top-only
theorem does not apply to the next-to-top boundary primitive. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2300000

noncomputable section
open Function
open scoped BigOperators Matrix

namespace CannasHarness.Ch17HodgeStar

variable {d k l : ℕ}

/-- Ordered concatenation of actual Gram inputs is natural under
the same map applied to each vector, without a full-degree constraint. -/
private theorem wedgePullRow_comp_append {X Y : Type*} (f : X → Y) (u : Fin k → X) (v : Fin l → X) :
    f ∘ Fin.append u v = Fin.append (f ∘ u) (f ∘ v) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [Function.comp_apply,Fin.append_left]
  · intro j
    simp only [Function.comp_apply,Fin.append_right]

theorem hodgeRowPull_actualExteriorWedge_gram (A : RealMetricMatrix d)
    (u : Fin k → CoordSpace d) (v : Fin l → CoordSpace d) :
    hodgeRowPull A (k+l) (actualExteriorWedge (metricGramWedge u) (metricGramWedge v)) =
      actualExteriorWedge (hodgeRowPull A k (metricGramWedge u))
        (hodgeRowPull A l (metricGramWedge v)) := by
  rw [actualExteriorWedge_on_gram,hodgeRowPull_gram_adjoint,hodgeRowPull_gram_adjoint,hodgeRowPull_gram_adjoint,
    actualExteriorWedge_on_gram,wedgePullRow_comp_append]

/-- Native wedge covariance for every pair of degrees, with no
invertibility of the actual real linear map and no orientation assumption. -/
theorem hodgeRowPull_actualExteriorWedge (A : RealMetricMatrix d) (a : CoordAlt d k) (b : CoordAlt d l) :
    hodgeRowPull A (k+l) (actualExteriorWedge a b) =
      actualExteriorWedge (hodgeRowPull A k a) (hodgeRowPull A l b) := by
  have hb (s : CoordSubset d k) (t : CoordSubset d l) :
      hodgeRowPull A (k+l) (actualExteriorWedge (coordinateWedge s) (coordinateWedge t)) =
        actualExteriorWedge (hodgeRowPull A k (coordinateWedge s)) (hodgeRowPull A l (coordinateWedge t)) := by
    have hh := hodgeRowPull_actualExteriorWedge_gram A (orderedCoordFrame s) (orderedCoordFrame t)
    simp only [metricGramWedge_ordered_frame] at hh
    exact hh
  have hp (s : CoordSubset d k) (c : CoordAlt d l) :
      hodgeRowPull A (k+l) (actualExteriorWedge (coordinateWedge s) c) =
        actualExteriorWedge (hodgeRowPull A k (coordinateWedge s)) (hodgeRowPull A l c) := by
    rw [← coordinateWedge_basis_expansion c]
    simp only [actualExteriorWedge_sum_right,actualExteriorWedge_smul_right,map_sum,map_smul,hb]
  rw [← coordinateWedge_basis_expansion a]
  simp only [actualExteriorWedge_sum_left,actualExteriorWedge_smul_left,map_sum,map_smul,hp]

/-- The literal field operation uses the native Fréchet derivative
in every slot. In particular this is not restricted to top degree. -/
theorem actualChartPullForm_actualExteriorWedge (F : CoordSpace d → CoordSpace d)
    (a : CoordSpace d → CoordAlt d k) (b : CoordSpace d → CoordAlt d l) :
    actualChartPullForm F (fun y => actualExteriorWedge (a y) (b y)) =
      fun x => actualExteriorWedge (actualChartPullForm F a x) (actualChartPullForm F b x) := by
  funext x
  rw [actualChartPullForm_by_rows,actualChartPullForm_by_rows F a x,actualChartPullForm_by_rows F b x]
  exact hodgeRowPull_actualExteriorWedge (coordinateDerivativeRows F x) (a (F x)) (b (F x))

theorem actualExteriorWedge_actualLinearPull (L : CoordSpace d →L[ℝ] CoordSpace d)
    (a : CoordAlt d k) (b : CoordAlt d l) :
    (actualExteriorWedge a b).compContinuousLinearMap L =
      actualExteriorWedge (a.compContinuousLinearMap L) (b.compContinuousLinearMap L) := by
  have h := congrFun (actualChartPullForm_actualExteriorWedge (fun v => L v) (fun _ => a) (fun _ => b))
    (0 : CoordSpace d)
  simp only [actualChartPullForm,ContinuousLinearMap.fderiv] at h
  exact h

#print axioms hodgeRowPull_actualExteriorWedge_gram
#print axioms hodgeRowPull_actualExteriorWedge
#print axioms actualChartPullForm_actualExteriorWedge
#print axioms actualExteriorWedge_actualLinearPull
end CannasHarness.Ch17HodgeStar
