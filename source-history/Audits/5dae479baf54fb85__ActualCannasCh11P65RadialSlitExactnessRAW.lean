import CannasHarness.Chapter11ActualS3OverlapPotentialExists

/-! The real puncture now has a genuine smooth scalar potential for
every specified truly closed smooth covector; local potentials are
no longer external premises for the slit-star gluing. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3700000
noncomputable section
open Set
open scoped ContDiff
open CannasHarness.Smooth.Ch11ActualRadialMesh
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates

theorem raw_actual_puncture_potential_no_supplied_local_potentials
    (A : X → Cov) (hA : ContDiffOn ℝ ∞ A ({0}ᶜ : Set X))
    (hc : ∀ x : X, x ≠ 0 → ∀ v w : X, fderiv ℝ A x v w = fderiv ℝ A x w v) :
    ∃ h : X → ℝ, ContDiffOn ℝ ∞ h ({0}ᶜ : Set X) ∧
      ∀ x : X, x ≠ 0 → HasFDerivAt h (A x) x :=
  actual_punctured_three_space_closed_covector_has_true_potential hA hc

def ns : OpenPartialHomeomorph X X := actualNorth.symm.trans actualSouth

theorem raw_actual_s3_compatible_primitive_difference_now_has_potential
    (A B : X → Cov) (ΩN ΩS : X → AltTwo) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (h₁ : ∀ x, actualCoordinateExterior A x = ΩN x)
    (h₂ : ∀ y, actualCoordinateExterior B y = ΩS y)
    (hΩ : ∀ p : S3, p ∈ actualNorth.source → p ∈ actualSouth.source → ∀ u : Fin 2 → X,
        ΩN (actualNorth p) u = ΩS (actualSouth p)
          (fun i => fderiv ℝ (ns : X → X) (actualNorth p) (u i))) :
    ∃ h : X → ℝ, ContDiffOn ℝ ∞ h ({0}ᶜ : Set X) ∧
      ∀ x : X, x ≠ 0 → HasFDerivAt h
        (A x - (B (ns x)).comp (fderiv ℝ (ns : X → X) x)) x :=
  actual_same_s3_primitive_difference_has_genuine_puncture_potential
    1 actualNorthSign actualSouthSign hA hB h₁ h₂ hΩ

#print axioms raw_actual_puncture_potential_no_supplied_local_potentials
#print axioms raw_actual_s3_compatible_primitive_difference_now_has_potential

