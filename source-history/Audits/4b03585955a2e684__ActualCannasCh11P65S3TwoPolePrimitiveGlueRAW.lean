import CannasHarness.Chapter11ActualS3PatchedPrimitiveChartPair

/-! Literal proof audit for the original same S³ two-chart cutoff,
using opposite actual pole zero extensions and the checked signs. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3400000
noncomputable section
open Set
open scoped BigOperators ContDiff
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates

def rawTransition : OpenPartialHomeomorph X X := actualNorth.symm.trans actualSouth

theorem raw_both_cutoffs_have_actual_zero_neighborhoods (χ : ActualPlateau12) (h : X → ℝ) :
    (∀ x : X, (∑ i, (x i)^2) < 1 → actualPoleCorrectionDirect χ h x = 0) ∧
    (∀ y : X, (∑ i, (y i)^2) < 1/2 →
      actualPoleCorrectionReverse 1 actualNorthSign actualSouthSign χ h y = 0) :=
  ⟨fun _ hx => actual_pole_correction_direct_zero_near_origin χ h hx,
    fun _ hy => actual_pole_correction_reverse_zero_near_origin 1 actualNorthSign actualSouthSign χ h hy⟩

theorem raw_both_cutoffs_are_smooth_including_the_deleted_poles
    (χ : ActualPlateau12) (h : X → ℝ) (hh : ContDiffOn ℝ ∞ h ({0}ᶜ : Set X)) :
    ContDiff ℝ ∞ (actualPoleCorrectionDirect χ h) ∧
    ContDiff ℝ ∞ (actualPoleCorrectionReverse 1 actualNorthSign actualSouthSign χ h) :=
  ⟨actual_direct_correction_is_globally_smooth χ hh,
    actual_reverse_correction_is_globally_smooth 1 actualNorthSign actualSouthSign χ hh⟩

theorem raw_literal_signed_glue_uses_same_original_sphere_point
    (χ : ActualPlateau12) (h : X → ℝ) (A B : X → Cov)
    (hh : ContDiffOn ℝ ∞ h ({0}ᶜ : Set X))
    (hpot : ∀ x : X, x ≠ 0 → HasFDerivAt h
      (A x - (B (rawTransition x)).comp (fderiv ℝ (rawTransition : X → X) x)) x)
    (p : S3) (hpN : p ∈ actualNorth.source) (hpS : p ∈ actualSouth.source) (v : X) :
    A (actualNorth p) v -
        fderiv ℝ (actualPoleCorrectionDirect χ h) (actualNorth p) v =
      B (actualSouth p) (fderiv ℝ (rawTransition : X → X) (actualNorth p) v) +
        fderiv ℝ (actualPoleCorrectionReverse 1 actualNorthSign actualSouthSign χ h)
          (actualSouth p) (fderiv ℝ (rawTransition : X → X) (actualNorth p) v) := by
  have he := actual_two_corrected_primitives_agree_at_true_sphere_point 1 actualNorthSign
    actualSouthSign χ A B hh hpot p hpN hpS
  exact congrArg (fun L : Cov => L v) he

theorem raw_true_chart_data_have_original_exterior
    (χ : ActualPlateau12) (h : X → ℝ) (A B : X → Cov) (ΩN ΩS : X → AltTwo)
    (hh : ContDiffOn ℝ ∞ h ({0}ᶜ : Set X)) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hN : ∀ x, actualCoordinateExterior A x = ΩN x)
    (hS : ∀ y, actualCoordinateExterior B y = ΩS y)
    (hpot : ∀ x : X, x ≠ 0 → HasFDerivAt h
      (A x - (B (rawTransition x)).comp (fderiv ℝ (rawTransition : X → X) x)) x) :
    ∃ P : ActualSmoothPrimitiveChartPair 1 actualNorthSign actualSouthSign ΩN ΩS,
      ∀ x : X,
        P.first x = A x - fderiv ℝ (actualPoleCorrectionDirect χ h) x ∧
        P.second x = B x + fderiv ℝ (actualPoleCorrectionReverse 1 actualNorthSign actualSouthSign χ h) x :=
  ⟨actual_given_overlap_potential_patches_primitive_charts 1 actualNorthSign actualSouthSign
    χ hh hA hB hN hS hpot, fun _ => ⟨rfl,rfl⟩⟩

#print axioms raw_both_cutoffs_have_actual_zero_neighborhoods
#print axioms raw_both_cutoffs_are_smooth_including_the_deleted_poles
#print axioms raw_literal_signed_glue_uses_same_original_sphere_point
#print axioms raw_true_chart_data_have_original_exterior

