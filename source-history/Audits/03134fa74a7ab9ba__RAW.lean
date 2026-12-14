import CannasHarness.Chapter24ActualShiftedRegularLevelComparison
import CannasHarness.Chapter24ActualResidualZeroRegular

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Function Set Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualShiftedRegularLevelComparisonRaw
open Ch24ActualShiftedRegularLevelComparison Ch24ActualResidualRegular Ch30ActualSliceLevelAtlas

variable {D E G M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (ξ : D →L[ℝ] ℝ)
  (hFree : ∀ x : M, μ x = ξ → ∀ g : G, ψ.action g x = x → g = 1)

theorem literalFixedMomentAndShiftedZeroLevelGeometry :
    let P := {x : M // μ x = ξ}
    let Z := {x : M // μ x - ξ = 0}
    let K := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ (D →L[ℝ] ℝ)))
    let hR : ∀ p : P, Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val) :=
      fun p ↦ actualMomentDerivative_surjective_of_free ψ w μ hm p.val (hFree p.val p.property)
    letI : ChartedSpace K P := actualOriginalFixedShiftAtlas (E := E) μ ξ hm.smooth hR
    letI : ChartedSpace K Z := actualTranslatedZeroShiftAtlas (E := E) μ ξ hm.smooth hR
    let jP : P → M := Subtype.val
    let jZ : Z → M := Subtype.val
    ∃ d : P ≃ₘ⟮𝓘(ℝ,K),𝓘(ℝ,K)⟯ Z, jZ ∘ (d : P → Z) = jP ∧
      jP ∘ (d.symm : Z → P) = jZ ∧
      (∀ p : P, (mfderiv 𝓘(ℝ,K) 𝓘(ℝ,E) jZ (d p) : K →L[ℝ] E).comp
        (mfderiv 𝓘(ℝ,K) 𝓘(ℝ,K) (d : P → Z) p) = mfderiv 𝓘(ℝ,K) 𝓘(ℝ,E) jP p) ∧
      Form.pullback (E := K) (d : P → Z) (Form.pullback (E := K) jZ w.form) =
        Form.pullback (E := K) jP w.form := by
  let hR (p : {x : M // μ x = ξ}) : Surjective
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val) :=
    actualMomentDerivative_surjective_of_free ψ w μ hm p.val (hFree p.val p.property)
  exact ⟨actualFixedShiftLevelDiffeomorph (E := E) μ ξ hm.smooth hR,
    (actual_fixedShiftLevelDiffeomorph_inclusions (E := E) μ ξ hm.smooth hR).1,
    (actual_fixedShiftLevelDiffeomorph_inclusions (E := E) μ ξ hm.smooth hR).2,
    actual_fixedShiftLevelDiffeomorph_tangent (E := E) μ ξ hm.smooth hR,
    actual_fixedShiftLevelDiffeomorph_pullback (E := E) μ ξ hm.smooth hR w.form⟩

#print axioms literalFixedMomentAndShiftedZeroLevelGeometry
end CannasHarness.Smooth.Ch24ActualShiftedRegularLevelComparisonRaw
