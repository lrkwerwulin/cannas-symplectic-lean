import CannasHarness.Chapter11ActualPunctureRadialPotentialExists
import CannasHarness.Chapter11ActualS3TruePrimitiveOverlapClosed

/-! Apply actual slit-star potential existence to the original
same-sphere compatible local primitive difference, not a substituted
example. The local 2-form primitives remain supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3650000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
open Set
open scoped ContDiff
open Ch11ActualRadialMesh

theorem actual_same_s3_primitive_difference_has_genuine_puncture_potential
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    {A B : X → Cov} {Ω₁ Ω₂ : X → AltTwo}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (h₁ : ∀ x, actualCoordinateExterior A x = Ω₁ x)
    (h₂ : ∀ y, actualCoordinateExterior B y = Ω₂ y)
    (hΩ : actualTwoFormsAgreeAcrossTrueSphere s hs ht Ω₁ Ω₂) :
    ∃ h : X → ℝ, ContDiffOn ℝ ∞ h ({0}ᶜ : Set X) ∧
      ∀ x : X, x ≠ 0 → HasFDerivAt h (actualStereoPrimitiveDifference s hs ht A B x) x := by
  apply actual_punctured_three_space_closed_covector_has_true_potential
    (actual_stereo_difference_smooth_on_true_puncture s hs ht hA hB)
  intro y hy v w
  exact actual_stereo_difference_has_symmetric_covector_derivative s hs ht
    (hA.of_le ENat.LEInfty.out) (hB.of_le ENat.LEInfty.out) h₁ h₂ hΩ hy v w

#print axioms actual_same_s3_primitive_difference_has_genuine_puncture_potential
end CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates

