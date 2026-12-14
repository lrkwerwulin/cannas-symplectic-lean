import CannasHarness.Chapter17ActualHodgeOrientedPairing
import CannasHarness.Chapter17ActualMetricHodgeStarSquare

/-! The genuine variable positive-metric pointwise integrand, not
the integrated Hodge pairing. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2000000

noncomputable section
open scoped BigOperators Matrix

namespace CannasHarness.Ch17HodgeStar

variable {d k l : ℕ}

private def euclideanPairingRight (a : CoordAlt d k) : CoordAlt d k →L[ℝ] ℝ :=
  ∑ s : CoordSubset d k, a (orderedCoordFrame s) •
    ContinuousAlternatingMap.apply ℝ (CoordSpace d) ℝ (orderedCoordFrame s)

private theorem euclideanPairingRight_apply (a b : CoordAlt d k) :
    euclideanPairingRight a b = actualHodgePointwisePairing a b := by
  rw [euclideanPairingRight,actualHodgePointwisePairing]
  simp only [_root_.sum_apply,_root_.smul_apply,ContinuousAlternatingMap.apply_apply,smul_eq_mul]

theorem actualHodgePointwisePairing_gram_read (a : CoordAlt d k) (w : Fin k → CoordSpace d) :
    actualHodgePointwisePairing a (metricGramWedge w) = a w := by
  calc
    _ = ∑ s : CoordSubset d k, a (orderedCoordFrame s) * coordinateWedge s w := by
      unfold actualHodgePointwisePairing
      apply Finset.sum_congr rfl
      intro s _
      rw [metricGramWedge_swap w (orderedCoordFrame s),metricGramWedge_ordered_frame]
    _ = _ := by
      have he := congrArg (fun b : CoordAlt d k => b w) (coordinateWedge_basis_expansion a)
      simpa only [ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul] using he

/-- The true transpose adjoint on arbitrary alternating covectors,
for any actual row transformation, not only orthogonal changes. -/
theorem actualHodgePointwisePairing_row_adjoint (A : RealMetricMatrix d) (a b : CoordAlt d k) :
    actualHodgePointwisePairing (hodgeRowPull A k a) b =
      actualHodgePointwisePairing a (hodgeRowPull Aᵀ k b) := by
  let L := euclideanPairingRight (hodgeRowPull A k a)
  let R := (euclideanPairingRight a).comp (hodgeRowPull Aᵀ k)
  have hs (s : CoordSubset d k) : L (coordinateWedge s) = R (coordinateWedge s) := by
    change euclideanPairingRight (hodgeRowPull A k a) (coordinateWedge s) =
      euclideanPairingRight a (hodgeRowPull Aᵀ k (coordinateWedge s))
    rw [euclideanPairingRight_apply,euclideanPairingRight_apply,
      ← metricGramWedge_ordered_frame s,actualHodgePointwisePairing_gram_read,
      hodgeRowPull_gram_adjoint,Matrix.transpose_transpose,actualHodgePointwisePairing_gram_read,
      hodgeRowPull_eval]
  rw [← euclideanPairingRight_apply,← euclideanPairingRight_apply]
  change L b = R b
  rw [← coordinateWedge_basis_expansion b]
  simp only [map_sum,map_smul,hs]

/-- Pairing induced on the actual exterior cotangent degree by
the genuine inverse of the supplied metric matrix. -/
def coordinateMetricPointwisePairing (G : RealMetricMatrix d) (a b : CoordAlt d k) : ℝ :=
  actualHodgePointwisePairing a (hodgeRowPull G⁻¹ k b)

def coordinateMetricPointwisePairingRight (G : RealMetricMatrix d) (a : CoordAlt d k) :
    CoordAlt d k →L[ℝ] ℝ :=
  (euclideanPairingRight a).comp (hodgeRowPull G⁻¹ k)

theorem coordinateMetricPointwisePairingRight_apply (G : RealMetricMatrix d) (a b : CoordAlt d k) :
    coordinateMetricPointwisePairingRight G a b = coordinateMetricPointwisePairing G a b :=
  euclideanPairingRight_apply a (hodgeRowPull G⁻¹ k b)

def coordinateMetricPointwisePairingLeft (G : RealMetricMatrix d) (b : CoordAlt d k) :
    CoordAlt d k →L[ℝ] ℝ :=
  euclideanPairingRight (hodgeRowPull G⁻¹ k b)

theorem coordinateMetricPointwisePairingLeft_apply (G : RealMetricMatrix d) (a b : CoordAlt d k) :
    coordinateMetricPointwisePairingLeft G b a = coordinateMetricPointwisePairing G a b := by
  rw [coordinateMetricPointwisePairingLeft,euclideanPairingRight_apply,
    actualHodgePointwisePairing_symm,coordinateMetricPointwisePairing]

/-- The literal top shuffle from the book, with the true input
metric star and its normalized oriented volume. -/
theorem actualTopWedge_metricStar_is_pairing_volume (h : k+l=d) (G : RealMetricMatrix d)
    (a b : CoordAlt d k) :
    actualTopWedge h a (coordinateMetricStar h G b) =
      coordinateMetricPointwisePairing G a b • actualCoordinateMetricVolume G := by
  rw [coordinateMetricStar,actualTopWedge_smul_right,actualTopWedge_star_is_pairing_volume,
    coordinateMetricPointwisePairing,actualCoordinateMetricVolume,smul_smul,smul_smul,mul_comm]

theorem coordinateMetricPointwisePairing_symm (G : RealMetricMatrix d)
    (hG : Gᵀ=G) (a b : CoordAlt d k) :
    coordinateMetricPointwisePairing G a b = coordinateMetricPointwisePairing G b a := by
  rw [coordinateMetricPointwisePairing,coordinateMetricPointwisePairing,
    actualHodgePointwisePairing_symm a (hodgeRowPull G⁻¹ k b),
    actualHodgePointwisePairing_row_adjoint,Matrix.transpose_nonsing_inv,hG]

theorem coordinateMetricPointwisePairing_right_nondegenerate
    (G : RealMetricMatrix d) (hG : PositiveCoordinateMetric G) (b : CoordAlt d k)
    (hb : ∀ a : CoordAlt d k, coordinateMetricPointwisePairing G a b = 0) : b=0 := by
  have hz := hb (hodgeRowPull G⁻¹ k b)
  have he := (actualHodgePointwisePairing_eq_zero_iff (hodgeRowPull G⁻¹ k b)).mp hz
  have he' := congrArg (hodgeRowPull G k) he
  have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr (coordinateMetric_det_positive G hG).ne'
  rw [hodgeRowPull_comp_actual,Matrix.mul_nonsing_inv G hu,hodgeRowPull_one,map_zero] at he'
  exact he'

theorem coordinateMetricPointwisePairing_metric_duals (G : RealMetricMatrix d)
    (hG : PositiveCoordinateMetric G) (u v : Fin k → CoordSpace d) :
    coordinateMetricPointwisePairing G (coordinateGGram G u) (coordinateGGram G v) =
      (Matrix.of fun (i j : Fin k) => v i ⬝ᵥ (G *ᵥ u j)).det := by
  rw [coordinateMetricPointwisePairing,hodgeRowPull_inverse_GGram G hG,
    actualHodgePointwisePairing_gram_read,coordinateGGram_eval G hG.1]

/-- Actual rectangular Gram matrix of the given ordered tuple. -/
def coordinateMetricTupleGram (G : RealMetricMatrix d) (u : Fin k → CoordSpace d) :
    RealMetricMatrix k :=
  (Matrix.of u) * G * (Matrix.of u)ᵀ

theorem coordinateMetricTupleGram_entry (G : RealMetricMatrix d) (u : Fin k → CoordSpace d)
    (i j : Fin k) :
    coordinateMetricTupleGram G u i j = u i ⬝ᵥ (G *ᵥ u j) := by
  rw [coordinateMetricTupleGram,Matrix.mul_assoc]
  simp only [Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply,Matrix.mulVec,dotProduct]

theorem coordinateMetricTupleGram_eval (G : RealMetricMatrix d) (u : Fin k → CoordSpace d)
    (x y : CoordSpace k) :
    x ⬝ᵥ (coordinateMetricTupleGram G u *ᵥ y) =
      (x ᵥ* Matrix.of u) ⬝ᵥ (G *ᵥ (y ᵥ* Matrix.of u)) := by
  rw [coordinateMetricTupleGram,Matrix.mulVec_vecMul,← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec,Matrix.mul_assoc]

theorem coordinateMetricTupleGram_positive (G : RealMetricMatrix d) (hG : PositiveCoordinateMetric G)
    (u : Fin k → CoordSpace d)
    (hu : ∀ c : CoordSpace k, c ᵥ* Matrix.of u = 0 → c=0) :
    PositiveCoordinateMetric (coordinateMetricTupleGram G u) := by
  refine ⟨?_,?_⟩
  · rw [coordinateMetricTupleGram,Matrix.transpose_mul,Matrix.transpose_mul,
      Matrix.transpose_transpose,hG.1,Matrix.mul_assoc]
  · intro c hc
    rw [coordinateMetricTupleGram_eval]
    exact hG.2 _ (fun hz => hc (hu c hz))

/-- True positive square on a decomposable metric dual of an
independent actual tuple. This does not assume full-form positivity. -/
theorem coordinateMetricPointwisePairing_independent_dual_pos
    (G : RealMetricMatrix d) (hG : PositiveCoordinateMetric G) (u : Fin k → CoordSpace d)
    (hu : ∀ c : CoordSpace k, c ᵥ* Matrix.of u = 0 → c=0) :
    0 < coordinateMetricPointwisePairing G (coordinateGGram G u) (coordinateGGram G u) := by
  have he : (Matrix.of fun (i j : Fin k) => u i ⬝ᵥ (G *ᵥ u j)) = coordinateMetricTupleGram G u := by
    ext i j
    exact (coordinateMetricTupleGram_entry G u i j).symm
  rw [coordinateMetricPointwisePairing_metric_duals G hG,he]
  exact coordinateMetric_det_positive _ (coordinateMetricTupleGram_positive G hG u hu)

#print axioms actualHodgePointwisePairing_gram_read
#print axioms actualHodgePointwisePairing_row_adjoint
#print axioms coordinateMetricPointwisePairingRight_apply
#print axioms coordinateMetricPointwisePairingLeft_apply
#print axioms actualTopWedge_metricStar_is_pairing_volume
#print axioms coordinateMetricPointwisePairing_symm
#print axioms coordinateMetricPointwisePairing_right_nondegenerate
#print axioms coordinateMetricPointwisePairing_metric_duals
#print axioms coordinateMetricTupleGram_entry
#print axioms coordinateMetricTupleGram_eval
#print axioms coordinateMetricTupleGram_positive
#print axioms coordinateMetricPointwisePairing_independent_dual_pos
end CannasHarness.Ch17HodgeStar
