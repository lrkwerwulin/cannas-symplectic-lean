import CannasHarness.Chapter17ActualExteriorMetricCodifferentialNilpotent

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped ContDiff
open CannasHarness.Ch17HodgeStar

theorem raw_Ch17_1_native_real_exterior_Hessian_derivative {d k : ℕ}
    (a : CoordField d k) (x : CoordSpace d) (ha : ContDiffAt ℝ 2 a x) (u : CoordSpace d) :
    fderiv ℝ (fun y => ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ a y)) x u =
      ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (fderiv ℝ a) x u) :=
  congrArg (fun L : CoordSpace d →L[ℝ] CoordAlt d (k+1) => L u)
    (frameExterior_actual_fderiv_of_C2 a x ha)

theorem raw_Ch17_1_native_real_exterior_twice_all_degrees {d k : ℕ}
    (U : Set (CoordSpace d)) (hU : IsOpen U) (a : CoordField d k)
    (ha : ContDiffOn ℝ 2 a U) (x : CoordSpace d) (hx : x ∈ U) :
    ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℝ (fun y => ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ a y)) x) = 0 :=
  frameExterior_square_zero_on_open hU ha hx

theorem raw_Ch17_1_native_metric_twice_codiff_literal_sign {d k l : ℕ}
    (G : CoordSpace d → RealMetricMatrix d) (U : Set (CoordSpace d)) (hU : IsOpen U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    (h : ((k+1)+1)+l=d) (a : CoordField d ((k+1)+1))
    (x : CoordSpace d) (hx : x ∈ U) :
    metricCodifferential G (lowerEdgeDegree h) (metricCodifferential G h a) x =
      (((-1 : ℝ)^(d*((k+1)+1)+1)) *
        (((-1 : ℝ)^(d*(((k+1)+1)+1)+1)) * (-1 : ℝ)^((k+1)*(l+1)))) •
        coordinateMetricStar (mirrorEdgeDegree (lowerEdgeDegree h)) (G x)
          (frameExterior (frameExterior (fun y => coordinateMetricStar h (G y) (a y))) x) :=
  metricCodifferential_square_signed_on_open G hU hp h a hx

theorem raw_Ch17_1_actual_two_to_zero_metric_smooth {d l : ℕ}
    (G : CoordSpace d → RealMetricMatrix d) (U : Set (CoordSpace d)) (hU : IsOpen U)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    (h : 2+l=d) (a : CoordField d 2) (ha : ContDiffOn ℝ ∞ a U)
    (x : CoordSpace d) (hx : x ∈ U) :
    metricCodifferential G (show 1+(l+1)=d from lowerEdgeDegree (k:=1) h)
      (metricCodifferential G h a) x = 0 :=
  metricCodifferential_square_zero_on_open G hU hG hp (k:=0) h ha hx

#print axioms raw_Ch17_1_native_real_exterior_Hessian_derivative
#print axioms raw_Ch17_1_native_real_exterior_twice_all_degrees
#print axioms raw_Ch17_1_native_metric_twice_codiff_literal_sign
#print axioms raw_Ch17_1_actual_two_to_zero_metric_smooth
