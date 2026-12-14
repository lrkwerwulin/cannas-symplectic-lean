import CannasHarness.Chapter11ActualS3PuncturedSlitPrimitive

/-! Literal model of the punctured N/S overlap used for Cannas's p.65 b011.
The chart domains below are the complements of the two actual closed rays. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
noncomputable section
open Set
open scoped ContDiff
open CannasHarness.Smooth.Ch11ActualS3Slit

theorem raw_actual_puncture_stars_are_the_literal_ray_complements :
    slitStar 1 = {x : Fin 3 → ℝ | x 0 ≤ 0 ∧ x 1 = 0 ∧ x 2 = 0}ᶜ ∧
      slitStar (-1) = {x : Fin 3 → ℝ | 0 ≤ x 0 ∧ x 1 = 0 ∧ x 2 = 0}ᶜ := by
  constructor
  · ext x
    change (0 < 1*x 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0) ↔ ¬(x 0 ≤ 0 ∧ x 1 = 0 ∧ x 2 = 0)
    simp only [one_mul, not_and_or, not_le]
  · ext x
    change (0 < (-1)*x 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0) ↔ ¬(0 ≤ x 0 ∧ x 1 = 0 ∧ x 2 = 0)
    simp only [neg_one_mul, neg_pos, not_and_or, not_le]

theorem raw_actual_reflected_ray_overlap_is_the_axis_complement :
    slitStar 1 ∩ slitStar (-1) = ({x : Fin 3 → ℝ | x 1 = 0 ∧ x 2 = 0})ᶜ := by
  rw [actual_star_slits_intersection]
  ext x
  change (x 1 ≠ 0 ∨ x 2 ≠ 0) ↔ ¬(x 1 = 0 ∧ x 2 = 0)
  rw [not_and_or]

theorem raw_literal_two_radial_domains_are_open_star_convex :
    IsOpen (slitStar 1) ∧ IsOpen (slitStar (-1)) ∧
      StarConvex ℝ (![1,0,0] : Fin 3 → ℝ) (slitStar 1) ∧
      StarConvex ℝ (![-1,0,0] : Fin 3 → ℝ) (slitStar (-1)) :=
  ⟨actual_slit_star_open 1, actual_slit_star_open (-1), actual_slit_starConvex one_ne_zero,
    actual_slit_starConvex (by norm_num)⟩

theorem raw_literal_primitive_is_smooth_and_has_given_derivative_on_true_punctured_space
    (A : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] ℝ)
    (f g : (Fin 3 → ℝ) → ℝ)
    (hdf : ∀ x, (0 < x 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0) → HasFDerivAt f (A x) x)
    (hdg : ∀ x, (x 0 < 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0) → HasFDerivAt g (A x) x)
    (hf : ContDiffOn ℝ ∞ f (slitStar 1)) (hg : ContDiffOn ℝ ∞ g (slitStar (-1))) :
    ∃ F : (Fin 3 → ℝ) → ℝ, ContDiffOn ℝ ∞ F ({0}ᶜ : Set (Fin 3 → ℝ)) ∧
      ∀ x, x ≠ 0 → HasFDerivAt F (A x) x := by
  apply actual_punctured_overlap_glue_local_primitive A f g _ _ hf hg
  · intro x hx
    change 0 < 1*x 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 at hx
    exact hdf x (by simpa only [one_mul] using hx)
  · intro x hx
    change 0 < (-1)*x 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 at hx
    exact hdg x (by simpa only [neg_one_mul, neg_pos] using hx)

#print axioms raw_actual_puncture_stars_are_the_literal_ray_complements
#print axioms raw_actual_reflected_ray_overlap_is_the_axis_complement
#print axioms raw_literal_two_radial_domains_are_open_star_convex
#print axioms raw_literal_primitive_is_smooth_and_has_given_derivative_on_true_punctured_space

