import CannasHarness.HW23ActualTangentWeightOrientation

set_option autoImplicit false
set_option warningAsError true
open Set Topology Complex
open scoped Manifold ContDiff

namespace CannasHarness.Raw
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas
open CannasHarness.Smooth.HW23ActualTangentWeightOrientation

theorem literal_actual_radian_fixed_weight_frame_orientation
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (J : ModelWithCorners ℝ E H) [IsManifold J ∞ M]
    [AddAction (AddCircle (2 * Real.pi)) M] (p : M)
    (act : letI := actualAddCircleChartedSpace (2 * Real.pi) Real.two_pi_pos
      ContMDiff ((𝓘(ℝ,ℝ)).prod J) J ∞
        (fun gq : AddCircle (2 * Real.pi) × M => gq.1 +ᵥ gq.2))
    (fixed : ∀ g : AddCircle (2 * Real.pi), g +ᵥ p = p)
    (normInvariant : ∀ (g : AddCircle (2 * Real.pi)) (v : E),
      ‖(show E from mfderiv J J (fun q : M => g +ᵥ q) p v)‖ = ‖v‖)
    (e f : E ≃ₗᵢ[ℝ] ℂ) :
    let D : AddCircle (2 * Real.pi) → E →L[ℝ] E :=
      fun g => mfderiv J J (fun q : M => g +ᵥ q) p
    let w := fun a : E ≃ₗᵢ[ℝ] ℂ =>
      (deriv (fun t : ℝ => a (D (t : AddCircle (2 * Real.pi)) (a.symm 1))) 0).im
    let d := LinearMap.det (e.symm.trans f).toLinearEquiv.toLinearMap
    (d = 1 ∨ d = -1) ∧ w f = d * w e ∧ |w f| = |w e| :=
  actualFixedFrameWeight_change J p act fixed normInvariant e f

#print axioms literal_actual_radian_fixed_weight_frame_orientation
end CannasHarness.Raw
