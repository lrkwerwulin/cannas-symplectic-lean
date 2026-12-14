import CannasHarness.Chapter17ActualMetricHodgeStarSquare

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped ContDiff Matrix
open CannasHarness.Ch17HodgeStar

theorem raw_Ch17_1_literal_inverse_density_and_metric_star_square {d k l : ℕ}
    (h : k+l=d) (G : RealMetricMatrix d)
    (hSym : Gᵀ=G) (hPos : ∀ u : CoordSpace d, u ≠ 0 → 0 < u ⬝ᵥ (G *ᵥ u))
    (α : CoordAlt d k) :
    Real.sqrt G.det • coordinateHodgeStar ((Nat.add_comm l k).trans h)
      (hodgeRowPull G⁻¹ l (Real.sqrt G.det • coordinateHodgeStar h (hodgeRowPull G⁻¹ k α))) =
      (-1 : ℝ)^(k*l) • α :=
  coordinateMetricStar_square h G ⟨hSym,hPos⟩ α

theorem raw_Ch17_1_literal_metric_star_inverse_both_ways {d k l : ℕ}
    (h : k+l=d) (G : RealMetricMatrix d) (hG : PositiveCoordinateMetric G)
    (a : CoordAlt d k) (b : CoordAlt d l) :
    (-1 : ℝ)^(k*l) • coordinateMetricStar ((Nat.add_comm l k).trans h) G
      (coordinateMetricStar h G a) = a ∧
    coordinateMetricStar h G ((-1 : ℝ)^(k*l) • coordinateMetricStar ((Nat.add_comm l k).trans h) G b) = b := by
  let e := coordinateMetricStarEquiv h G hG
  exact ⟨e.symm_apply_apply a,e.apply_symm_apply b⟩

theorem raw_Ch17_1_native_smooth_square_on_actual_domain {d k l : ℕ}
    (h : k+l=d) (U : Set (CoordSpace d)) (G : CoordSpace d → RealMetricMatrix d)
    (α : CoordSpace d → CoordAlt d k)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x)) (hα : ContDiffOn ℝ ∞ α U) :
    Set.EqOn (fun x => Real.sqrt (G x).det • coordinateHodgeStar ((Nat.add_comm l k).trans h)
      (hodgeRowPull (G x)⁻¹ l
        (Real.sqrt (G x).det • coordinateHodgeStar h (hodgeRowPull (G x)⁻¹ k (α x)))))
      (fun x => (-1 : ℝ)^(k*l) • α x) U :=
  (coordinateMetricStar_square_smoothOn h U G α hG hp hα).2

theorem raw_Ch17_1_arbitrary_metric_negative_square_in_real_dimension_two
    (G : RealMetricMatrix 2) (hG : PositiveCoordinateMetric G) (α : CoordAlt 2 1) :
    coordinateMetricStar (show 1+1=2 by decide) G
      (coordinateMetricStar (show 1+1=2 by decide) G α) = -α := by
  have hs := coordinateMetricStar_square (k:=1) (l:=1) (show 1+1=2 by decide) G hG α
  rw [show (1 : ℕ)*1=1 by decide,pow_one,neg_one_smul ℝ α] at hs
  exact hs

theorem raw_Ch17_1_star_square_in_dimension_zero
    (G : RealMetricMatrix 0) (hG : PositiveCoordinateMetric G) (α : CoordAlt 0 0) :
    coordinateMetricStar (show 0+0=0 by decide) G
      (coordinateMetricStar (show 0+0=0 by decide) G α) = α := by
  simpa using coordinateMetricStar_square (k:=0) (l:=0) (show 0+0=0 by decide) G hG α

#print axioms raw_Ch17_1_literal_inverse_density_and_metric_star_square
#print axioms raw_Ch17_1_literal_metric_star_inverse_both_ways
#print axioms raw_Ch17_1_native_smooth_square_on_actual_domain
#print axioms raw_Ch17_1_arbitrary_metric_negative_square_in_real_dimension_two
#print axioms raw_Ch17_1_star_square_in_dimension_zero
