import CannasHarness.Chapter17ActualFlatTorusNativeHermitian

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function
open scoped Manifold ContDiff ComplexConjugate BigOperators
open CannasHarness.Ch17ActualFlatComplexTorus

namespace CannasHarness.Raw.Ch17ActualFlatTorusHermitian

variable {n : ℕ}
local notation "I₀" => 𝓘(ℝ,Fin n → ℂ)

theorem original_torus_topology_unchanged (L : (Fin n → ℂ) ≃L[ℝ] (Fin (2*n) → ℝ)) :
    (flatTorusQuotientMetric L).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace ((Fin n → ℂ) ⧸ flatTorusLattice L)) :=
  flatTorusQuotientMetric_topology L

theorem original_lattice_projection_euclidean_ball_isometry
    (L : (Fin n → ℂ) ≃L[ℝ] (Fin (2*n) → ℝ)) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : EuclideanSpace ℂ (Fin n),
      @Isometry (Metric.ball a r) ((Fin n → ℂ) ⧸ flatTorusLattice L)
        inferInstance (flatTorusQuotientMetric L).toPseudoEMetricSpace
        (fun x => flatTorusProjection L (flatTorusHilbertReadout n x.1)) ∧
      (fun x : EuclideanSpace ℂ (Fin n) => flatTorusProjection L (flatTorusHilbertReadout n x)) ''
        Metric.ball a r =
        @Metric.ball _ (flatTorusQuotientMetric L).toPseudoMetricSpace
          (flatTorusProjection L (flatTorusHilbertReadout n a)) r := by
  exact ⟨flatTorusMetricBallRadius L,flatTorusMetricBallRadius_pos L,
    fun a => ⟨flatTorusHilbertOriginalProjection_isometry_ball L a,
              flatTorusHilbertOriginalProjection_ball_image L a _⟩⟩

theorem original_quotient_metric_distance_is_period_infimum
    (L : (Fin n → ℂ) ≃L[ℝ] (Fin (2*n) → ℝ)) (x y : Fin n → ℂ) :
    @dist _ (flatTorusQuotientMetric L).toDist (flatTorusProjection L x) (flatTorusProjection L y) =
      sInf ((fun s : EuclideanSpace ℂ (Fin n) => ‖(flatTorusHilbertReadout n).symm (x-y)+s‖) ''
        {s | flatTorusHilbertReadout n s ∈ flatTorusLattice L}) :=
  flatTorusQuotientMetric_original_translate_inf L x y

theorem original_projection_derivative_hermitian
    (L : (Fin n → ℂ) ≃L[ℝ] (Fin (2*n) → ℝ)) (z u v : Fin n → ℂ) :
    let d := mfderiv I₀ I₀ (flatTorusProjection L) z
    flatTorusNativeHermitian L (flatTorusProjection L z) (d u) (d v) =
      ∑ j : Fin n, v j * conj (u j) := by
  exact (flatTorusNativeHermitian_actual_pullback L z u v).trans (flatEuclideanHermitian_slots u v)

theorem original_projection_derivative_euclidean_gram
    (L : (Fin n → ℂ) ≃L[ℝ] (Fin (2*n) → ℝ)) (z u v : Fin n → ℂ) :
    let d := mfderiv I₀ I₀ (flatTorusProjection L) z
    flatTorusNativeMetric L (flatTorusProjection L z) (d u) (d v) =
      ∑ j : Fin n, ((u j).re * (v j).re + (u j).im * (v j).im) := by
  exact (flatTorusNativeMetric_actual_pullback L z u v).trans (flatEuclideanMetric_slots u v)

theorem original_positive_native_gram_and_imaginary_form (L : FlatTorusMark n)
    (p : (Fin n → ℂ) ⧸ flatTorusLattice L) (u v : TangentSpace I₀ p) (hu : u ≠ 0) :
    0 < flatTorusNativeMetric L p u u ∧
    flatTorusNativeMetric L p u v = flatTorusNativeMetric L p v u ∧
    flatTorusNativeMetric L p (flatTorusNativeJ L p u) (flatTorusNativeJ L p v) =
      flatTorusNativeMetric L p u v ∧
    (flatTorusNativeHermitian L p u v).re = flatTorusNativeMetric L p u v ∧
    (flatTorusNativeHermitian L p u v).im = flatTorusNativeOmega L p u v :=
  ⟨flatTorusNativeMetric_pos L p u hu,flatTorusNativeMetric_symm L p u v,
   flatTorusNativeMetric_J_isometry L p u v,flatTorusNativeHermitian_re L p u v,
   flatTorusNativeHermitian_im L p u v⟩

theorem original_gram_has_constant_coefficients (L : FlatTorusMark n) (a : Fin n → ℂ) :
    ContDiff ℝ ∞ (flatTorusNativeChartMetric L a) ∧
    (∀ z, flatTorusNativeChartMetric L a z = flatEuclideanMetric n) ∧
    ∀ z, fderiv ℝ (flatTorusNativeChartMetric L a) z = 0 :=
  ⟨(flatTorusNativeChartMetric_smooth_and_D_zero L a).1,
   flatTorusNativeChartMetric_constant L a,
   (flatTorusNativeChartMetric_smooth_and_D_zero L a).2⟩

#print axioms original_torus_topology_unchanged
#print axioms original_lattice_projection_euclidean_ball_isometry
#print axioms original_quotient_metric_distance_is_period_infimum
#print axioms original_projection_derivative_hermitian
#print axioms original_projection_derivative_euclidean_gram
#print axioms original_positive_native_gram_and_imaginary_form
#print axioms original_gram_has_constant_coefficients

end CannasHarness.Raw.Ch17ActualFlatTorusHermitian
