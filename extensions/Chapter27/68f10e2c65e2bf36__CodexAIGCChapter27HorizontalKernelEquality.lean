import CannasHarness.CodexAIGCChapter27SymmetricDualForms
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

set_option autoImplicit false
namespace CannasHarness.Smooth.Ch27HorizontalKernelEquality
open ContinuousLinearMap Ch27SymmetricDualForms
variable {X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ X]

/-- Inclusion of the horizontal derivative into the Hessian kernel, plus
equality of dimensions, gives the exact kernel in the new coordinates. -/
theorem horizontal_eq_kernel (B : Form X) (D : (E × V) ≃L[ℝ] X)
    (hann : ∀ b : E, B (D (b,0)) = 0)
    (hdim : Module.finrank ℝ (LinearMap.ker B.toLinearMap) = Module.finrank ℝ E) :
    ∀ x : X, B x = 0 ↔ ∃ b : E, D (b,0) = x := by
  let A : E →ₗ[ℝ] X :=
    D.toContinuousLinearMap.toLinearMap.comp (inl ℝ E V).toLinearMap
  have hAi : Function.Injective A := by
    intro a b hab
    exact congrArg Prod.fst (D.injective hab)
  have hl : LinearMap.range A ≤ LinearMap.ker B.toLinearMap := by
    rintro _ ⟨b, rfl⟩
    exact hann b
  have heq : LinearMap.range A = LinearMap.ker B.toLinearMap :=
    Submodule.eq_of_le_of_finrank_le hl
      (hdim.trans (LinearMap.finrank_range_of_inj hAi).symm).le
  intro x
  change x ∈ LinearMap.ker B.toLinearMap ↔ x ∈ LinearMap.range A
  rw [heq]

end CannasHarness.Smooth.Ch27HorizontalKernelEquality
