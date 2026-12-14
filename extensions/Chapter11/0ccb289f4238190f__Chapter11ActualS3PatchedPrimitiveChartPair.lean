import CannasHarness.Chapter11ActualS3SignedPrimitiveCorrections

/-! The two genuine corrected smooth one-forms preserve their original
exterior and give compatible data on both actual charts of S³. The
existence of the supplied 1-form potentials is a separate problem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4050000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
open Set
open scoped ContDiff
open Ch11ActualS3Stereo

theorem actual_curvature_of_true_smooth_gradient_zero {f : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : X) :
    actualCoordinateExterior (fderiv ℝ f) x = 0 := by
  have h₂ : ContDiffAt ℝ 2 f x := hf.contDiffAt.of_le ENat.LEInfty.out
  have hd := (h₂.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hs : IsSymmSndFDerivAt ℝ f x := h₂.isSymmSndFDerivAt (by simp)
  apply ContinuousAlternatingMap.ext
  intro u
  rw [actual_coordinate_exterior_on_slots hd, hs.eq (u 0) (u 1), sub_self]
  rfl

theorem actual_coordinate_exterior_add {A B : X → Cov} {x : X}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    actualCoordinateExterior (fun y => A y + B y) x =
      actualCoordinateExterior A x + actualCoordinateExterior B x := by
  have hd : DifferentiableAt ℝ (fun y => A y + B y) x := hA.add hB
  apply ContinuousAlternatingMap.ext
  intro u
  rw [actual_coordinate_exterior_on_slots hd, ContinuousAlternatingMap.add_apply,
    actual_coordinate_exterior_on_slots hA, actual_coordinate_exterior_on_slots hB,
    fderiv_fun_add hA hB]
  change
    (fderiv ℝ A x (u 0) (u 1) + fderiv ℝ B x (u 0) (u 1)) -
      (fderiv ℝ A x (u 1) (u 0) + fderiv ℝ B x (u 1) (u 0)) = _
  ring

theorem actual_corrected_first_preserves_true_exterior
    (χ : ActualPlateau12) {h : X → ℝ} {A : X → Cov}
    (hh : ContDiffOn ℝ ∞ h ({0}ᶜ : Set X))
    (hA : ContDiff ℝ ∞ A) (x : X) :
    actualCoordinateExterior (actualCorrectedFirstPrimitive χ h A) x =
      actualCoordinateExterior A x := by
  let k := actualPoleCorrectionDirect χ h
  have hk : ContDiff ℝ ∞ k := actual_direct_correction_is_globally_smooth χ hh
  have h₂ : ContDiffAt ℝ 2 k x := hk.contDiffAt.of_le ENat.LEInfty.out
  have hd : DifferentiableAt ℝ (fderiv ℝ k) x :=
    (h₂.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  change actualCoordinateExterior (fun z => A z - fderiv ℝ k z) x = _
  rw [actual_coordinate_exterior_sub (hA.contDiffAt.differentiableAt (by simp)) hd,
    actual_curvature_of_true_smooth_gradient_zero hk x, sub_zero]

theorem actual_corrected_second_preserves_true_exterior
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    (χ : ActualPlateau12) {h : X → ℝ} {B : X → Cov}
    (hh : ContDiffOn ℝ ∞ h ({0}ᶜ : Set X))
    (hB : ContDiff ℝ ∞ B) (y : X) :
    actualCoordinateExterior (actualCorrectedSecondPrimitive s hs ht χ h B) y =
      actualCoordinateExterior B y := by
  let k := actualPoleCorrectionReverse s hs ht χ h
  have hk : ContDiff ℝ ∞ k := actual_reverse_correction_is_globally_smooth s hs ht χ hh
  have h₂ : ContDiffAt ℝ 2 k y := hk.contDiffAt.of_le ENat.LEInfty.out
  have hd : DifferentiableAt ℝ (fderiv ℝ k) y :=
    (h₂.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  change actualCoordinateExterior (fun z => B z + fderiv ℝ k z) y = _
  rw [actual_coordinate_exterior_add (hB.contDiffAt.differentiableAt (by simp)) hd,
    actual_curvature_of_true_smooth_gradient_zero hk y, add_zero]

structure ActualSmoothPrimitiveChartPair
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1) (Ω₁ Ω₂ : X → AltTwo) where
  first : X → Cov
  second : X → Cov
  first_smooth : ContDiff ℝ ∞ first
  second_smooth : ContDiff ℝ ∞ second
  first_exterior : ∀ x, actualCoordinateExterior first x = Ω₁ x
  second_exterior : ∀ y, actualCoordinateExterior second y = Ω₂ y
  same_sphere_overlap :
    ∀ p : S3, p ∈ (actualStereo s hs).source → p ∈ (actualStereo (-s) ht).source →
      first (actualStereo s hs p) =
        (second (actualStereo (-s) ht p)).comp
          (fderiv ℝ (actualStereoSwitch s hs ht : X → X) (actualStereo s hs p))

def actual_given_overlap_potential_patches_primitive_charts
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    (χ : ActualPlateau12) {h : X → ℝ} {A B : X → Cov} {Ω₁ Ω₂ : X → AltTwo}
    (hh : ContDiffOn ℝ ∞ h ({0}ᶜ : Set X))
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hAN : ∀ x, actualCoordinateExterior A x = Ω₁ x)
    (hBS : ∀ y, actualCoordinateExterior B y = Ω₂ y)
    (hpot : ∀ x : X, x ≠ 0 → HasFDerivAt h (actualStereoPrimitiveDifference s hs ht A B x) x) :
    ActualSmoothPrimitiveChartPair s hs ht Ω₁ Ω₂ where
  first := actualCorrectedFirstPrimitive χ h A
  second := actualCorrectedSecondPrimitive s hs ht χ h B
  first_smooth :=
    hA.sub ((actual_direct_correction_is_globally_smooth χ hh).fderiv_right (by simp))
  second_smooth :=
    hB.add ((actual_reverse_correction_is_globally_smooth s hs ht χ hh).fderiv_right (by simp))
  first_exterior x := (actual_corrected_first_preserves_true_exterior χ hh hA x).trans (hAN x)
  second_exterior y :=
    (actual_corrected_second_preserves_true_exterior s hs ht χ hh hB y).trans (hBS y)
  same_sphere_overlap := actual_two_corrected_primitives_agree_at_true_sphere_point s hs ht χ A B hh hpot

#print axioms actual_curvature_of_true_smooth_gradient_zero
#print axioms actual_corrected_first_preserves_true_exterior
#print axioms actual_corrected_second_preserves_true_exterior
#print axioms actual_given_overlap_potential_patches_primitive_charts
end CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates

