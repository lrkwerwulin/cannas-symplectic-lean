import CannasHarness.Chapter30ActualCompactEmbeddedSmoothLift

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw

variable {H X F E Z M : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace H X]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Actual ambient C-infinity inverse germ at an original immersion
point, not just a differentiable inverse or raw tangent projection. -/
theorem raw_actual_immersion_Cinfty_left_inverse
    (i : Z → M) (hi : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i) (z : Z)
    (hDI : Injective (show F →L[ℝ] E from mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i z)) :
    ∃ r : M → Z, r (i z)=z ∧ ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ r (i z) ∧
      ∀ᶠ z' in 𝓝 z, r (i z')=z' :=
  actual_native_immersion_has_smooth_left_inverse_germ i hi z hDI

variable [CompactSpace Z] [T2Space M]

/-- Check the raw original level lift with literal level-target
equation rather than a supplied smooth field or lift witness. -/
theorem raw_actual_original_level_admits_true_smooth_lift
    (i : ClosedSubmanifold F Z E M) (μ : M → ℝ) (hLevel : range i.inclusion=μ ⁻¹' {0})
    (f : X → M) (hf : ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,E) ∞ f)
    (hZero : ∀ p, μ (f p)=0) :
    ∃ g : X → Z, ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,F) ∞ g ∧ i.inclusion ∘ g=f := by
  refine actual_compact_embedded_native_smooth_lift_exists i f hf ?_
  rintro _ ⟨p,rfl⟩
  rw [hLevel]
  exact Set.mem_singleton_iff.mpr (hZero p)

#print axioms raw_actual_immersion_Cinfty_left_inverse
#print axioms raw_actual_original_level_admits_true_smooth_lift
end CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw
