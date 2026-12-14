import CannasHarness.HW23ActualOrthogonalSurfaceWeight

set_option autoImplicit false
set_option warningAsError true
open Complex Function

namespace CannasHarness.Raw
open CannasHarness.Smooth.HW23ActualOrthogonalSurfaceWeight

theorem literal_free_off_origin_orthogonal_circle_plane_signed_weight
    [AddAction (AddCircle (2 * Real.pi)) ℂ]
    (A : AddCircle (2 * Real.pi) → ℂ ≃ₗᵢ[ℝ] ℂ)
    (hA : ∀ g z, A g z = g +ᵥ z)
    (free : ∀ (g : AddCircle (2 * Real.pi)) (z : ℂ), z ≠ 0 → g +ᵥ z = z → g = 0)
    (smoothAtZero : DifferentiableAt ℝ
      (fun t : ℝ => (t : AddCircle (2 * Real.pi)) +ᵥ (1 : ℂ)) 0) :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
      (∀ (t : ℝ) (z : ℂ),
        (t : AddCircle (2 * Real.pi)) +ᵥ z = Complex.exp ((n : ℂ) * I * (t : ℂ)) * z) ∧
      (∀ z : ℂ, HasDerivAt (fun t : ℝ => (t : AddCircle (2 * Real.pi)) +ᵥ z)
        ((n : ℂ) * I * z) 0) := by
  have h := smoothAtZero.hasDerivAt
  obtain ⟨n,hn,hc,ht⟩ := actualOrthogonalCirclePlane_free_signedWeight A hA h
    (fun g hg => free g 1 one_ne_zero hg)
  refine ⟨n,hn,ht,?_⟩
  intro z
  have he : (fun t : ℝ => (t : AddCircle (2 * Real.pi)) +ᵥ z) =
      (fun t : ℝ => radianPlaneTimeCoefficient t * z) :=
    funext fun t => actualOrthogonalCirclePlane_complexLinear A hA _ _
  rw [he,← hc]
  exact h.mul_const z

#print axioms literal_free_off_origin_orthogonal_circle_plane_signed_weight
end CannasHarness.Raw
