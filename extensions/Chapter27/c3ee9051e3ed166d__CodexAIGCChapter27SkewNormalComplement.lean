import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false

namespace CannasHarness.Smooth.Ch27SkewNormalComplement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For an actual skew adjoint operator on the positive invariant metric,
the image is complementary to the kernel. No periodicity assumption enters. -/
theorem isCompl_range_ker_of_inner_skew (A : E →ₗ[ℝ] E)
    (hA : ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y)) :
    IsCompl A.range A.ker := by
  have hD : Disjoint A.range A.ker := by
    rw [Submodule.disjoint_def]
    intro x hxR hxK
    obtain ⟨u,rfl⟩ := hxR
    have hz : A (A u) = 0 := hxK
    have eq := hA (A u) u
    rw [hz, inner_zero_left] at eq
    have hz0 : inner ℝ (A u) (A u) = 0 := by linarith
    exact inner_self_eq_zero.mp hz0
  exact IsCompl.of_eq hD.eq_bot (Submodule.eq_top_of_disjoint A.range A.ker
    (A.finrank_range_add_finrank_ker).symm.le hD)

/-- The image is itself invariant and the restricted operator is injective. -/
theorem restricted_range_injective_of_inner_skew (A : E →ₗ[ℝ] E)
    (hA : ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y)) :
    Function.Injective (A.restrict
      (show ∀ x ∈ A.range, A x ∈ A.range from fun x _ ↦ ⟨x,rfl⟩) : A.range →ₗ[ℝ] A.range) := by
  let T : A.range →ₗ[ℝ] A.range := A.restrict (fun x _ ↦ ⟨x,rfl⟩)
  change Function.Injective T
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  apply Subtype.ext
  have hxK : (x : E) ∈ A.ker := congrArg Subtype.val hx
  exact (Submodule.disjoint_def.mp (isCompl_range_ker_of_inner_skew A hA).disjoint) _ x.property hxK

end CannasHarness.Smooth.Ch27SkewNormalComplement
