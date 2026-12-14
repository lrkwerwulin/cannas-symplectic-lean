import CannasHarness.Chapter17ActualTopExteriorShuffle
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Sqrt

/-! The true pointwise star for the actual variable positive real
coordinate metric and its normalized oriented volume. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2200000

noncomputable section
open Function Set
open scoped Matrix BigOperators

namespace CannasHarness.Ch17HodgeStar

variable {d k l : ℕ}

abbrev RealMetricMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def PositiveCoordinateMetric (G : RealMetricMatrix d) : Prop :=
  Gᵀ=G ∧ ∀ x : CoordSpace d, x ≠ 0 → 0 < x ⬝ᵥ (G *ᵥ x)

private theorem metric_det_nonzero (G : RealMetricMatrix d)
    (hG : ∀ x : CoordSpace d, x ≠ 0 → 0 < x ⬝ᵥ (G *ᵥ x)) :
    G.det ≠ 0 := by
  intro hz
  obtain ⟨v,hn,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have h := hG v hn
  rw [hv,dotProduct_zero] at h
  exact (lt_irrefl (0 : ℝ)) h

private def metricSegment (G : RealMetricMatrix d) (t : ℝ) : RealMetricMatrix d :=
  (1-t) • (1 : RealMetricMatrix d) + t • G

private theorem metricSegment_positive (G : RealMetricMatrix d)
    (hG : ∀ x : CoordSpace d, x ≠ 0 → 0 < x ⬝ᵥ (G *ᵥ x))
    (t : ℝ) (ht : t ∈ Icc 0 1) (v : CoordSpace d) (hv : v ≠ 0) :
    0 < v ⬝ᵥ (metricSegment G t *ᵥ v) := by
  have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)
  have hnz : v ⬝ᵥ v ≠ 0 := by
    intro hz
    apply hv
    funext j
    exact (Finset.sum_mul_self_eq_zero_iff Finset.univ v).mp hz j (Finset.mem_univ j)
  have hp : 0 < v ⬝ᵥ v := lt_of_le_of_ne hnn hnz.symm
  rw [metricSegment,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
    Matrix.one_mulVec,dotProduct_add,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul]
  by_cases ht0 : t=0
  · simpa [ht0] using hp
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hnn)
      (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) (hG v hv))

/-- The actual real positive quadratic form has positive determinant:
its identity segment never acquires a null vector. -/
theorem coordinateMetric_det_positive (G : RealMetricMatrix d) (hG : PositiveCoordinateMetric G) :
    0 < G.det := by
  let f := fun t : ℝ => (metricSegment G t).det
  have hcont : Continuous (metricSegment G) := by
    apply continuous_matrix
    intro i j
    simp only [metricSegment,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  have hf : Continuous f := hcont.matrix_det
  have h0 : f 0=1 := by simp [f,metricSegment]
  have h1 : f 1=G.det := by simp [f,metricSegment]
  rw [← h1]
  by_contra! h
  have hz : (0 : ℝ) ∈ Icc (f 1) (f 0) := ⟨h,by rw [h0]; norm_num⟩
  obtain ⟨t,ht,hvt⟩ := (intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf.continuousOn) hz
  exact metric_det_nonzero _ (metricSegment_positive G hG.2 t ht) hvt

theorem hodgeRowAction_comp_matrix (A B : RealMetricMatrix d) (x : CoordSpace d) :
    hodgeRowAction B (hodgeRowAction A x) = hodgeRowAction (A*B) x := by
  rw [hodgeRowAction_vecMul B,hodgeRowAction_vecMul A,hodgeRowAction_vecMul (A*B),
    Matrix.vecMul_vecMul]

theorem hodgeRowAction_one (x : CoordSpace d) :
    hodgeRowAction (1 : RealMetricMatrix d) x = x := by
  rw [hodgeRowAction_vecMul,Matrix.vecMul_one]

theorem hodgeRowPull_one (α : CoordAlt d k) :
    hodgeRowPull (1 : RealMetricMatrix d) k α = α := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [hodgeRowPull_eval]
  congr 1
  funext i
  exact hodgeRowAction_one (v i)

/-- Determinant of the actual g-dual covectors. The Gram readout
below verifies that it uses the supplied symmetric metric. -/
def coordinateGGram (G : RealMetricMatrix d) (u : Fin k → CoordSpace d) : CoordAlt d k :=
  metricGramWedge (hodgeRowAction G ∘ u)

theorem coordinateGGram_eval (G : RealMetricMatrix d) (hSym : Gᵀ=G)
    (u v : Fin k → CoordSpace d) :
    coordinateGGram G u v =
      (Matrix.of fun (i j : Fin k) => v i ⬝ᵥ (G *ᵥ u j)).det := by
  rw [coordinateGGram,metricGramWedge_eval]
  congr 1
  ext i j
  change v i ⬝ᵥ hodgeRowAction G (u j) = v i ⬝ᵥ (G *ᵥ u j)
  rw [hodgeRowAction_vecMul,← Matrix.mulVec_transpose,hSym]

theorem hodgeRowPull_inverse_GGram (G : RealMetricMatrix d) (hg : PositiveCoordinateMetric G)
    (u : Fin k → CoordSpace d) :
    hodgeRowPull G⁻¹ k (coordinateGGram G u) = metricGramWedge u := by
  have hi : IsUnit G.det := isUnit_iff_ne_zero.mpr (coordinateMetric_det_positive G hg).ne'
  have ht : (G⁻¹)ᵀ=G⁻¹ := by rw [Matrix.transpose_nonsing_inv,hg.1]
  rw [coordinateGGram,hodgeRowPull_gram_adjoint,ht]
  congr 1
  funext j
  change hodgeRowAction G⁻¹ (hodgeRowAction G (u j)) = u j
  rw [hodgeRowAction_comp_matrix,Matrix.mul_nonsing_inv G hi,hodgeRowAction_one]

/-- Actual metric Hodge star in a positively oriented real
coordinate chart, with the Riemannian volume normalization. -/
def coordinateMetricStar (h : k+l=d) (G : RealMetricMatrix d) (α : CoordAlt d k) :
    CoordAlt d l :=
  Real.sqrt G.det • coordinateHodgeStar h (hodgeRowPull G⁻¹ k α)

theorem coordinateMetricStar_GGram (h : k+l=d) (G : RealMetricMatrix d)
    (hg : PositiveCoordinateMetric G) (u : Fin k → CoordSpace d) :
    coordinateMetricStar h G (coordinateGGram G u) =
      Real.sqrt G.det • metricVolumeTail h u := by
  rw [coordinateMetricStar,hodgeRowPull_inverse_GGram G hg,coordinateHodgeStar_metric_volume]

theorem coordinateMetricStar_one (h : k+l=d) (α : CoordAlt d k) :
    coordinateMetricStar h (1 : RealMetricMatrix d) α = coordinateHodgeStar h α := by
  have hI : (1 : RealMetricMatrix d)⁻¹ = 1 := by
    have hu : IsUnit ((1 : RealMetricMatrix d).det) := by simp
    simpa only [Matrix.one_mul] using Matrix.mul_nonsing_inv (1 : RealMetricMatrix d) hu
  rw [coordinateMetricStar,Matrix.det_one,Real.sqrt_one,hI,one_smul,hodgeRowPull_one]

/-- The genuine Gram wedges for a positive metric span, since its
matrix is invertible, so the original metric/volume rule is unique. -/
theorem coordinateMetricStar_unique (h : k+l=d) (G : RealMetricMatrix d)
    (hg : PositiveCoordinateMetric G) (T : CoordAlt d k →L[ℝ] CoordAlt d l)
    (hT : ∀ u : Fin k → CoordSpace d, T (coordinateGGram G u) =
      Real.sqrt G.det • metricVolumeTail h u) (α : CoordAlt d k) :
    T α = coordinateMetricStar h G α := by
  have hi : IsUnit G.det := isUnit_iff_ne_zero.mpr (coordinateMetric_det_positive G hg).ne'
  have hb (s : CoordSubset d k) : T (coordinateWedge s) =
      coordinateMetricStar h G (coordinateWedge s) := by
    let u : Fin k → CoordSpace d := hodgeRowAction G⁻¹ ∘ orderedCoordFrame s
    have hu : coordinateGGram G u = coordinateWedge s := by
      rw [coordinateGGram,← metricGramWedge_ordered_frame s]
      congr 1
      funext j
      change hodgeRowAction G (hodgeRowAction G⁻¹ (orderedCoordFrame s j)) =
        orderedCoordFrame s j
      rw [hodgeRowAction_comp_matrix,Matrix.nonsing_inv_mul G hi,hodgeRowAction_one]
    rw [← hu,hT,coordinateMetricStar_GGram h G hg]
  rw [← coordinateWedge_basis_expansion α]
  unfold coordinateMetricStar
  simp only [map_sum,map_smul]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [hb,coordinateMetricStar,smul_comm]

#print axioms coordinateMetric_det_positive
#print axioms hodgeRowAction_comp_matrix
#print axioms hodgeRowPull_one
#print axioms coordinateGGram_eval
#print axioms hodgeRowPull_inverse_GGram
#print axioms coordinateMetricStar_GGram
#print axioms coordinateMetricStar_one
#print axioms coordinateMetricStar_unique
end CannasHarness.Ch17HodgeStar
