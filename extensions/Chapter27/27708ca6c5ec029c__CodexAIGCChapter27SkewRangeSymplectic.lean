import CannasHarness.CodexAIGCChapter27SkewNormalComplement
import Mathlib.LinearAlgebra.Projection

set_option autoImplicit false

namespace CannasHarness.Smooth.Ch27SkewRangeSymplectic
open Ch27SkewNormalComplement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual restriction of the symplectic form to the positive-metric
normal image is nondegenerate. The fixed kernel is annihilated by this
image via infinitesimal symplectic invariance, not by an arbitrary
choice of complement. -/
theorem normal_range_pairing_nondegenerate (A : E →ₗ[ℝ] E)
    (hA : ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y))
    (Ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hΩ : ∀ x, (∀ y, Ω x y = 0) → x = 0)
    (hs : ∀ x y, Ω (A x) y + Ω x (A y) = 0)
    (u : A.range) (hu : ∀ v : A.range, Ω u v = 0) : u = 0 := by
  let J := A.range.prodEquivOfIsCompl A.ker (isCompl_range_ker_of_inner_skew A hA)
  apply Subtype.ext
  apply hΩ
  intro x
  let v := J.symm x
  have hv : (v.1 : E) + (v.2 : E) = x := J.apply_symm_apply x
  have hv₂ : A (v.2 : E) = 0 := v.2.property
  have horth : Ω (u : E) (v.2 : E) = 0 := by
    obtain ⟨z,hz⟩ := u.property
    have h := hs z (v.2 : E)
    rw [hz, hv₂, map_zero, add_zero] at h
    exact h
  calc Ω (u : E) x = Ω (u : E) ((v.1 : E) + (v.2 : E)) :=
        congrArg (Ω (u : E)) hv.symm
    _ = 0 := by rw [map_add,hu,horth,zero_add]

end CannasHarness.Smooth.Ch27SkewRangeSymplectic
