import CannasHarness.Chapter17ActualFlatTorusNativeKahlerTensor

/-! Literal Euclidean chart values and genuine native tangent data
on the same additive quotient, not a product placeholder. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000

noncomputable section
open Set Function
open scoped ContDiff Manifold BigOperators ComplexConjugate
open CannasHarness.Ch17ActualFlatComplexTorus

namespace Audit.FlatComplexTorusNativeKahler

variable {n : ℕ}
local notation "I₀" => 𝓘(ℝ,FlatTorusComplexPlane n)

theorem raw_flat_complex_torus_actual_euclidean_chart_value (L : FlatTorusMark n)
    (a z u v : FlatTorusComplexPlane n) :
    let C := (flatTorusBoxChart L a).symm
    let D := mfderiv I₀ I₀ C z
    flatTorusNativeOmega L (C z) (D u) (D v) =
      ∑ j : Fin n, ((u j).re*(v j).im-(u j).im*(v j).re) := by
  have h := congrArg (fun B : FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n →L[ℝ] ℝ => B u v)
    (flatTorusNativeChartOmega_exact_euclidean L a z)
  exact h.trans (flatEuclideanOmega_slots u v)

theorem raw_flat_complex_torus_actual_original_chart_normalization (L : FlatTorusMark n)
    (a z u v : FlatTorusComplexPlane n) :
    let C := (flatTorusBoxChart L a).symm
    let D := mfderiv I₀ I₀ C z
    (↑(flatTorusNativeOmega L (C z) (D u) (D v)) : ℂ) =
       (Complex.I * (↑((1:ℝ)/2):ℂ)) * ∑ j : Fin n, (u j*conj (v j)-v j*conj (u j)) :=
  flatTorusNativeChartOmega_complex_normalization L a z u v

theorem raw_flat_complex_torus_actual_positive_and_signed_closed (L : FlatTorusMark n) :
    (∀ (p : ActualFlatComplexTorus L) (u : TangentSpace I₀ p), u≠0 →
      0 < flatTorusNativeOmega L p u (flatTorusNativeJ L p u)) ∧
    ∀ a : FlatTorusComplexPlane n,
      let C := (flatTorusBoxChart L a).symm
      let F : FlatTorusComplexPlane n → FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n →L[ℝ] ℝ :=
        fun z =>
          let D : FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n := mfderiv I₀ I₀ C z
          let B : FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n →L[ℝ] ℝ :=
            flatTorusNativeOmega L (C z)
          B.bilinearComp D D
      ContDiff ℝ ∞ F ∧ ∀ z u v w,
        fderiv ℝ F z u v w-fderiv ℝ F z v u w+fderiv ℝ F z w u v = 0 :=
  ⟨flatTorusNativeOmega_J_positive L,fun a =>
    ⟨flatTorusNativeChartOmega_contDiff L a,flatTorusNativeChartOmega_signed_closed L a⟩⟩

theorem raw_flat_complex_torus_unnormalized_wedge_not_real :
    ¬ ∃ r : ℝ, (↑r:ℂ) = (1:ℂ)*conj Complex.I-Complex.I*conj (1:ℂ) := by
  rintro ⟨r,hr⟩
  have h := congrArg Complex.im hr
  norm_num [Complex.mul_im,Complex.conj_im,Complex.conj_re] at h

#print axioms raw_flat_complex_torus_actual_euclidean_chart_value
#print axioms raw_flat_complex_torus_actual_original_chart_normalization
#print axioms raw_flat_complex_torus_actual_positive_and_signed_closed
#print axioms raw_flat_complex_torus_unnormalized_wedge_not_real

end Audit.FlatComplexTorusNativeKahler
