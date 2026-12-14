import CannasHarness.HW23ActualFixedPointTangent

set_option autoImplicit false
set_option warningAsError true
open Set Topology Complex
open scoped Manifold ContDiff

namespace CannasHarness.Raw
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas
open CannasHarness.Smooth.HW23ActualFixedPointTangent

theorem literal_radian_fixed_tangent_representation
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    [AddAction (AddCircle (2 * Real.pi)) M] (p : M)
    (act : letI := actualAddCircleChartedSpace (2 * Real.pi) Real.two_pi_pos
      ContMDiff ((𝓘(ℝ,ℝ)).prod I) I ∞
        (fun gq : AddCircle (2 * Real.pi) × M => gq.1 +ᵥ gq.2))
    (fixed : ∀ g : AddCircle (2 * Real.pi), g +ᵥ p = p) :
    let D : AddCircle (2 * Real.pi) → E →L[ℝ] E :=
      fun g => mfderiv I I (fun q : M => g +ᵥ q) p
    (∀ g h, D (g+h) = (D g).comp (D h)) ∧
    (∃ rho : AddCircle (2 * Real.pi) → E ≃L[ℝ] E, ∀ g v, rho g v = D g v) ∧
    (∀ t : ℝ, ContDiffAt ℝ ∞ (fun u : ℝ => D (u : AddCircle (2 * Real.pi))) t) := by
  exact ⟨actualFixedTangent_add I p act fixed,
    ⟨actualFixedTangentEquiv I p act fixed,actualFixedTangentEquiv_apply I p act fixed⟩,
    actualFixedTangent_radian_smoothAt I p act fixed⟩

theorem literal_radian_fixed_tangent_orthogonal_integer_weight
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    [AddAction (AddCircle (2 * Real.pi)) M] (p : M)
    (act : letI := actualAddCircleChartedSpace (2 * Real.pi) Real.two_pi_pos
      ContMDiff ((𝓘(ℝ,ℝ)).prod I) I ∞
        (fun gq : AddCircle (2 * Real.pi) × M => gq.1 +ᵥ gq.2))
    (fixed : ∀ g : AddCircle (2 * Real.pi), g +ᵥ p = p)
    (e : E ≃ₗᵢ[ℝ] ℂ)
    (normInvariant : ∀ (g : AddCircle (2 * Real.pi)) (v : E),
      ‖(show E from mfderiv I I (fun q : M => g +ᵥ q) p v)‖ = ‖v‖) :
    ∃ n : ℤ,
      (∀ (t : ℝ) (v : E), e (mfderiv I I (fun q : M =>
        (t : AddCircle (2 * Real.pi)) +ᵥ q) p v) =
          Complex.exp ((n : ℂ) * Complex.I * (t : ℂ)) * e v) ∧
      (∀ v : E, HasDerivAt (fun t : ℝ => e (mfderiv I I (fun q : M =>
        (t : AddCircle (2 * Real.pi)) +ᵥ q) p v)) ((n : ℂ) * Complex.I * e v) 0) :=
  actualFixedTangentPlane_signedIntegerWeight I p act fixed e normInvariant

#print axioms literal_radian_fixed_tangent_representation
#print axioms literal_radian_fixed_tangent_orthogonal_integer_weight
end CannasHarness.Raw
