import CannasHarness.CodexAIGCChapter27SkewNormalComplement
import CannasHarness.CodexAIGCChapter27SkewPositiveDet
import Mathlib.Analysis.InnerProductSpace.Subspace

set_option autoImplicit false
namespace CannasHarness.Smooth.Ch27RestrictedSkewDet

open Ch27SkewNormalComplement Ch27SkewPositiveDet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual restriction of a skew generator to its image carries
the inherited positive metric, and has strictly positive determinant. -/
theorem det_pos_restriction_to_skew_image (A : E →ₗ[ℝ] E)
    (hA : ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y)) :
    (0 : ℝ) < (A.restrict
      (show ∀ x ∈ A.range, A x ∈ A.range from fun x _ ↦ ⟨x,rfl⟩) :
        A.range →ₗ[ℝ] A.range).det := by
  let T : A.range →ₗ[ℝ] A.range := A.restrict (fun x _ ↦ ⟨x,rfl⟩)
  let S := T.toContinuousLinearMap
  change 0 < S.det
  apply det_pos_of_inner_eq_zero S
  · intro x
    change inner ℝ (A (x : E)) (x : E) = 0
    have h := hA (x : E) (x : E)
    have hs := real_inner_comm (x : E) (A (x : E))
    linarith
  · intro h
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h)
      (LinearMap.ker_eq_bot.mpr (restricted_range_injective_of_inner_skew A hA))

end CannasHarness.Smooth.Ch27RestrictedSkewDet
