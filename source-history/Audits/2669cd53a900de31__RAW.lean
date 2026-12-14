import CannasHarness.Chapter17ActualScalarEuclideanHodgeLaplacian

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped BigOperators ContDiff
open CannasHarness.Ch17ScalarHodge

theorem raw_ch17_scalar_Hodge_Laplacian_original_sign (d : ℕ)
    (f : (Fin d → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (x : Fin d → ℝ) :
    euclideanScalarHodgeLaplacian d f x =
      -(∑ i : Fin d, fderiv ℝ
        (fun y => fderiv ℝ f y (euclideanAxis i)) x (euclideanAxis i)) :=
  euclideanScalarHodgeLaplacian_negative_PurePartials f hf x

theorem raw_ch17_true_degree_one_codifferential_on_df (n : ℕ)
    (f : (Fin (n+1) → ℝ) → ℝ) (x : Fin (n+1) → ℝ) :
    euclideanScalarHodgeLaplacian (n+1) f x =
      -(euclideanExterior (fun y => euclideanStarOne (fderiv ℝ f y)) x)
        (fun j => euclideanAxis j) := by
  change euclideanCodifferentialOne (fderiv ℝ f) x = _
  rw [euclideanCodifferentialOne,euclideanDegreeOneCodiffSign,neg_one_mul]
  rfl

theorem raw_ch17_coordinate_partial_is_actual_line_derivative (d : ℕ)
    (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (h : DifferentiableAt ℝ f x) :
    euclideanCoordPartial i f x =
      deriv (fun t : ℝ => f (x + t • euclideanAxis i)) 0 :=
  euclideanCoordPartial_deriv_line i f x h

theorem raw_ch17_degree_top_star_normalized (n : ℕ) :
    euclideanStarTop (euclideanVolume (n:=n)) = (1 : ℝ) :=
  euclideanStarTop_volume

#print axioms raw_ch17_scalar_Hodge_Laplacian_original_sign
#print axioms raw_ch17_true_degree_one_codifferential_on_df
#print axioms raw_ch17_coordinate_partial_is_actual_line_derivative
#print axioms raw_ch17_degree_top_star_normalized
