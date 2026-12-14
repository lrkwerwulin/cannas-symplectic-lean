import CannasHarness.Chapter23ActualShortCircleOrbitIntrinsic

set_option autoImplicit false
set_option warningAsError true
open scoped Manifold ContDiff

namespace CannasHarness.Raw
open CannasHarness.Smooth.Chapter23CircleOrbitPeriod

theorem literal_short_radian_circle_intrinsic_differential {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [T2Space M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddAction (AddCircle (2 * Real.pi)) M] [ContinuousVAdd (AddCircle (2 * Real.pi)) M]
    (hA : ContMDiff ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun z : ℝ × M => (z.1 : AddCircle (2 * Real.pi)) +ᵥ z.2))
    (x : M) [Finite (AddAction.stabilizer (AddCircle (2 * Real.pi)) x)] :
    let Q := AddCircle (2 * Real.pi /
      (Nat.card (AddAction.stabilizer (AddCircle (2 * Real.pi)) x) : ℝ))
    ∃ A : ChartedSpace ℝ Q,
      letI := A
      IsManifold 𝓘(ℝ,ℝ) ∞ Q ∧
      ∃ e : Q ≃ₜ AddAction.orbit (AddCircle (2 * Real.pi)) x,
        (∀ t : ℝ, (e (t : Q) : M) = (t : AddCircle (2 * Real.pi)) +ᵥ x) ∧
        ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ (fun q : Q => (e q : M)) ∧
        ∀ q : Q, Function.Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun y : Q => (e y : M)) q) := by
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  exact ⟨actualShortOrbitChartedSpace (2 * Real.pi) hp x,
    actualShortOrbit_atlas_isManifold (2 * Real.pi) hp x,
    actualShortOrbitHomeo (2 * Real.pi) hp x,
    actualShortOrbitHomeo_apply_mk (2 * Real.pi) hp x,
    actualShortOrbitAmbient_contMDiff (2 * Real.pi) hp hA x,
    actualShortOrbitAmbient_mfderiv_injective (2 * Real.pi) hp hA x⟩

#print axioms literal_short_radian_circle_intrinsic_differential
end CannasHarness.Raw
