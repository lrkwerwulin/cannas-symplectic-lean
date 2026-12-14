import CannasHarness.Chapter11ActualS3TruePrimitiveOverlapClosed

/-! Literal signed audit of the original same-sphere primitive comparison.
No chosen-pole or puncture condition is dropped. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000

noncomputable section
open Set
open scoped ContDiff BigOperators
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates

def ns : OpenPartialHomeomorph (Fin 3 → ℝ) (Fin 3 → ℝ) :=
  actualNorth.symm.trans actualSouth

theorem raw_real_ns_transition_derivative
    (x v : Fin 3 → ℝ) (hx : x ≠ 0) :
    fderiv ℝ (ns : (Fin 3 → ℝ) → Fin 3 → ℝ) x v =
      (∑ i, (x i)^2)⁻¹ • v - ((2*∑ i, x i*v i)/(∑ i, (x i)^2)^2) • x :=
  actual_stereo_switch_explicit_jet 1 actualNorthSign actualSouthSign hx v

theorem raw_both_actual_ns_jet_factors_inverse
    (x : Fin 3 → ℝ) (hx : x ≠ 0) :
    (fderiv ℝ (ns.symm : (Fin 3 → ℝ) → Fin 3 → ℝ) (ns x)).comp
      (fderiv ℝ (ns : (Fin 3 → ℝ) → Fin 3 → ℝ) x) =
        ContinuousLinearMap.id ℝ (Fin 3 → ℝ) ∧
    (fderiv ℝ (ns : (Fin 3 → ℝ) → Fin 3 → ℝ) x).comp
      (fderiv ℝ (ns.symm : (Fin 3 → ℝ) → Fin 3 → ℝ) (ns x)) =
        ContinuousLinearMap.id ℝ (Fin 3 → ℝ) :=
  ⟨actual_stereo_switch_jet_reverse_comp 1 actualNorthSign actualSouthSign hx,
    actual_stereo_switch_jet_forward_comp 1 actualNorthSign actualSouthSign hx⟩

theorem raw_actual_two_orderings_cancel_hessian
    (F : X → X) (A : X → Cov) (x v w : X)
    (hF : ContDiffAt ℝ 2 F x) (hA : DifferentiableAt ℝ A (F x)) :
    fderiv ℝ (fun y => (A (F y)).comp (fderiv ℝ F y)) x v w -
      fderiv ℝ (fun y => (A (F y)).comp (fderiv ℝ F y)) x w v =
    fderiv ℝ A (F x) (fderiv ℝ F x v) (fderiv ℝ F x w) -
      fderiv ℝ A (F x) (fderiv ℝ F x w) (fderiv ℝ F x v) := by
  change fderiv ℝ (actualCoordinatePullOne F A) x v w -
    fderiv ℝ (actualCoordinatePullOne F A) x w v = _
  rw [actual_coordinate_pull_one_fderiv hF hA, actual_coordinate_pull_one_fderiv hF hA,
    (hF.isSymmSndFDerivAt (by simp)).eq v w]
  ring

theorem raw_same_true_sphere_two_form_gives_closed_overlap_difference
    (A B : X → Cov) (ΩN ΩS : X → AltTwo)
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (hAN : ∀ x, actualCoordinateExterior A x = ΩN x)
    (hBS : ∀ x, actualCoordinateExterior B x = ΩS x)
    (hΩ : ∀ p : S3, p ∈ actualNorth.source → p ∈ actualSouth.source → ∀ u : Fin 2 → X,
      ΩN (actualNorth p) u = ΩS (actualSouth p)
        (fun i => fderiv ℝ (ns : X → X) (actualNorth p) (u i)))
    (x v w : X) (hx : x ≠ 0) :
    fderiv ℝ (fun y : X => A y - (B (ns y)).comp (fderiv ℝ (ns : X → X) y)) x v w =
      fderiv ℝ (fun y : X => A y - (B (ns y)).comp (fderiv ℝ (ns : X → X) y)) x w v :=
  actual_stereo_difference_has_symmetric_covector_derivative 1 actualNorthSign actualSouthSign
    hA hB hAN hBS hΩ hx v w

#print axioms raw_real_ns_transition_derivative
#print axioms raw_both_actual_ns_jet_factors_inverse
#print axioms raw_actual_two_orderings_cancel_hessian
#print axioms raw_same_true_sphere_two_form_gives_closed_overlap_difference

