import CannasHarness.CodexAIGCUnnumbered24ProductReduction
import CannasHarness.CodexAIGCUnnumbered24SmoothDescent

/-! Smooth descent of the literal second moment when the first-stage
projection is equipped with local smooth sections. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option Elab.async false
noncomputable section
open scoped ContDiff Manifold
open Set Function

namespace CannasHarness.Smooth
variable {D₁ G₁ D₂ G₂ E M : Type*}
  [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] [FiniteDimensional ℝ D₁]
  [NormedAddCommGroup D₂] [NormedSpace ℝ D₂] [FiniteDimensional ℝ D₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G₁] [TopologicalSpace G₁] [ChartedSpace D₁ G₁] [LieGroup 𝓘(ℝ, D₁) ∞ G₁]
  [Group G₂] [TopologicalSpace G₂] [ChartedSpace D₂ G₂] [LieGroup 𝓘(ℝ, D₂) ∞ G₂]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {ψ₁ : SmoothAction D₁ G₁ E M} {ψ₂ : SmoothAction D₂ G₂ E M}
  {w : SymplecticForm E M} {μ₁ : M → D₁ →L[ℝ] ℝ} {μ₂ : M → D₂ →L[ℝ] ℝ}
  (h₁ : IsMomentMap ψ₁ w μ₁)

local notation "Z" => ProductReductionFirstLevel μ₁
local notation "Q" => ProductReductionFirstQuotient h₁
local notation "π" => productReductionFirstProjection h₁

variable {F₀ F₁ : Type*}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]

/-- Section 24.3: the exact descended second moment is smooth for the
reduced charts once the inclusion is smooth and the original projection
has smooth local right inverses. -/
theorem productReductionSecondMoment_smooth_of_localSections
    (cZ : ChartedSpace F₀ Z) (cQ : ChartedSpace F₁ Q)
    (h₂ : IsMomentMap ψ₂ w μ₂)
    (hInv₂ : ∀ (a : G₁) (x : M), μ₂ (ψ₁.action a x) = μ₂ x) :
    letI : ChartedSpace F₀ Z := cZ
    letI : ChartedSpace F₁ Q := cQ
    ContMDiff 𝓘(ℝ,F₀) 𝓘(ℝ,E) ∞ (Subtype.val : Z → M) →
    (∀ q : Q, ∃ (U : Set Q) (s : Q → Z), IsOpen U ∧ q ∈ U ∧
      ContMDiffOn 𝓘(ℝ,F₁) 𝓘(ℝ,F₀) ∞ s U ∧ (∀ y ∈ U, π (s y) = y)) →
    ContMDiff 𝓘(ℝ,F₁) 𝓘(ℝ,D₂ →L[ℝ] ℝ) ∞ (productReductionSecondMoment h₁ hInv₂) := by
  letI : ChartedSpace F₀ Z := cZ
  letI : ChartedSpace F₁ Q := cQ
  intro hι hsec
  apply productReduction_contMDiff_of_localSections π _ ?_ hsec
  rw [productReductionSecondMoment_projection]
  exact h₂.smooth.comp hι

end CannasHarness.Smooth

#print axioms CannasHarness.Smooth.productReductionSecondMoment_smooth_of_localSections
