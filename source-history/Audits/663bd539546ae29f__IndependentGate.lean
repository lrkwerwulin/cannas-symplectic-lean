import CannasHarness.Chapter30OriginalCircleLevelTangentKernel

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

noncomputable section
open Set Filter Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw

theorem raw_one_real_circle_model_has_genuine_nontrivial_point
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace ℝ G] :
    ∃ g : G, g≠1 := real_group_native_exists_ne_one

section Model
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Actual level curves, not an abstract proxy for the ambient kernel. -/
theorem raw_kernel_curve_at_original_regular_value
    (μ : M → ℝ) (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ) (p : M) (v : E)
    (hR : Surjective (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ p))
    (hK : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ p) v=0) :
    ∃ c : ℝ → M, c 0=p ∧
      HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c 0 ((ContinuousLinearMap.id ℝ ℝ).smulRight v) ∧
      ∀ᶠ x in 𝓝 (0:ℝ), μ (c x)=μ p :=
  actual_native_regular_level_has_all_kernel_curves μ hμ p v hR hK

variable {F Z G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] [CompactSpace Z]
  [T2Space M] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ,ℝ) ∞ G]
  [PreconnectedSpace G]

/-- Directly test the genuine kernel lifting with original 30.6 level
data and no supplied regularity, differentiable inverse, or dimension. -/
theorem raw_actual_free_zero_level_gives_native_kernel_lifts
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (w : SymplecticForm E M) (μ : M → ℝ)
    (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ)
    (i : ClosedSubmanifold F Z E M) (hLevel : range i.inclusion=μ ⁻¹' {0})
    (hI : ∀ (g : G) (z : Z), i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (hFree : φ.IsFree)
    (hHam : ∀ (p : M) (v : E), (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ p) v =
      Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v)
    (z : Z) :
    let A : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i.inclusion z
    let B : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ (i.inclusion z)
    Surjective B ∧ (∀ v, B v=0 → ∃ u, A u=v) ∧
      Module.finrank ℝ F+1=Module.finrank ℝ E := by
  dsimp only
  let A : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i.inclusion z
  let B : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ (i.inclusion z)
  have h : Surjective B ∧ LinearMap.range A.toLinearMap=LinearMap.ker B.toLinearMap ∧
      Module.finrank ℝ F+1=Module.finrank ℝ E :=
    actual_free_circle_level_native_tangent_geometry ψ φ w μ hμ i 0 hLevel hI hFree hHam z
  refine ⟨h.1,?_,h.2.2⟩
  intro v hv
  change v∈LinearMap.range A.toLinearMap
  rw [h.2.1]
  exact hv
end Model

#print axioms raw_one_real_circle_model_has_genuine_nontrivial_point
#print axioms raw_kernel_curve_at_original_regular_value
#print axioms raw_actual_free_zero_level_gives_native_kernel_lifts
end CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw
