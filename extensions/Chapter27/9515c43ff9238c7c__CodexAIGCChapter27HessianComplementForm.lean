import CannasHarness.CodexAIGCChapter27SymmetricDualForms
import Mathlib.LinearAlgebra.Projection

set_option autoImplicit false
namespace CannasHarness.Smooth.Ch27HessianComplementForm
open Ch27SymmetricDualForms
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Projecting either argument to a complement along the Hessian kernel
preserves the value of the symmetric bilinear form. -/
theorem projection_preserves_form (B : Form X) (hB : ∀ x y, B x y = B y x)
    (W : Submodule ℝ X) (hWK : IsCompl W (LinearMap.ker B.toLinearMap)) (x y : X) :
    B (W.projection (LinearMap.ker B.toLinearMap) hWK x) (W.projection (LinearMap.ker B.toLinearMap) hWK y) = B x y := by
  let K := LinearMap.ker B.toLinearMap
  let P := W.projection K hWK
  have hx : B (x - P x) = 0 := W.sub_projection_mem hWK x
  have hy : B (y - P y) = 0 := W.sub_projection_mem hWK y
  have hxe : B x = B (P x) := by
    rw [map_sub, sub_eq_zero] at hx
    exact hx
  have hye : B y = B (P y) := by
    rw [map_sub, sub_eq_zero] at hy
    exact hy
  change B (P x) (P y) = B x y
  rw [← hxe, hB x (P y), ← hye, hB y x]

end CannasHarness.Smooth.Ch27HessianComplementForm
