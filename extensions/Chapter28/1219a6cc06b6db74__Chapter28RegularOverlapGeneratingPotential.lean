import CannasHarness.Chapter28ClosedOneFormScalarPotential
import CannasHarness.Chapter28LocalLogChoiceRigidity
import CannasHarness.Chapter28RegularTransitionClosedLog

/-!
# ACTUAL scalar generating potential on the SAME regular-overlap ball

First construct the actual log and native closed1-form; then use that
native exterior closedness to construct its TRUE scalar integral primitive.
No generating function or exactness/derivative equation is an assumption.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold Interval
namespace CannasHarness.Chapter28RegularOverlapGeneratingPotential
open CannasHarness.Smooth
open CannasHarness.Chapter28EquivariantMomentProduct
open CannasHarness.Chapter28MomentProductPullback
open CannasHarness.Chapter28CircleProductExponential
open CannasHarness.Chapter28VectorLogOneForm
open CannasHarness.Chapter28RegularChartOverlap
open CannasHarness.Chapter28RegularTransitionClosedLog
open CannasHarness.Chapter28ClosedOneFormScalarPotential
variable (n : ℕ) {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [ConnectedSpace M]
variable {ψ : SmoothAction (CirclePowerModel n) (CirclePower n) E M}
  {μ : M → CirclePowerModel n →L[ℝ] ℝ} {p q : M}

/-- Construct the actual centered scalar generating potential of the actual
regular transition in every positive genuine standard Circle-product dimension.
The potential is a TRUE interval integral; its native exactness is proved on
the SAME ball supplied by the actual local logarithm, with no further shrink. -/
theorem exists_regularOverlap_generatingPotential
    (C₁ : EquivariantMomentProduct ψ μ p) (C₂ : EquivariantMomentProduct ψ μ q)
    (w : SymplecticForm E M) (ht : IsSymplecticToric ψ w μ)
    (hz₁ : ∀ ξ ∈ C₁.U, ∀ α β : CirclePowerModel n →L[ℝ] ℝ, Form.eval₂ (baseTwoForm C₁ w) ξ α β = 0)
    (hz₂ : ∀ ξ ∈ C₂.U, ∀ α β : CirclePowerModel n →L[ℝ] ℝ, Form.eval₂ (baseTwoForm C₂ w) ξ α β = 0)
    (ξ₀ : CirclePowerModel n →L[ℝ] ℝ) (hξ₀ : ξ₀ ∈ overlapBase C₁ C₂) :
    ∃ r : ℝ, 0 < r ∧ ball ξ₀ r ⊆ overlapBase C₁ C₂ ∧
      ∃ k : (CirclePowerModel n →L[ℝ] ℝ) → CirclePowerModel n,
      ∃ S : (CirclePowerModel n →L[ℝ] ℝ) → ℝ,
        ContDiffOn ℝ ∞ k (ball ξ₀ r) ∧ k ξ₀ = 0 ∧
        (∀ ξ ∈ ball ξ₀ r, transitionGauge C₁ C₂ ξ =
          (circlePowerCalibratedExponential n).exp (k ξ) * transitionGauge C₁ C₂ ξ₀) ∧
        S = nativeOnePotential (logOneForm k) ξ₀ ∧
        (∀ ξ, S ξ = ∫ t in (0 : ℝ)..1, (ξ-ξ₀) (k (ξ₀+t•(ξ-ξ₀)))) ∧
        ContDiffOn ℝ ∞ S (ball ξ₀ r) ∧ S ξ₀ = 0 ∧ fderiv ℝ S ξ₀ = 0 ∧
        (∀ ξ ∈ ball ξ₀ r, ∀ α : CirclePowerModel n →L[ℝ] ℝ, fderiv ℝ S ξ α = α (k ξ)) ∧
        (∀ ξ ∈ ball ξ₀ r,
          extDeriv (fun η ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ
            (CirclePowerModel n →L[ℝ] ℝ) (Fin 0) (S η)) ξ = logOneForm k ξ) := by
  obtain ⟨r,hr,hsub,k,hk,hk₀,he,hη,hclosed⟩ :=
    exists_circleProduct_transition_closedLog n C₁ C₂ w ht hz₁ hz₂ ξ₀ hξ₀
  let S := nativeOnePotential (logOneForm k) ξ₀
  have hgrad (ξ : CirclePowerModel n →L[ℝ] ℝ) (hξ : ξ ∈ ball ξ₀ r)
      (α : CirclePowerModel n →L[ℝ] ℝ) : fderiv ℝ S ξ α = α (k ξ) :=
    (nativeOnePotential_fderiv_apply (logOneForm k) ξ₀ r hη hclosed hξ α).trans (logOneForm_apply k ξ α)
  have hD₀ : fderiv ℝ S ξ₀ = 0 := by
    apply ContinuousLinearMap.ext
    intro α
    rw [hgrad ξ₀ (mem_ball_self hr) α,hk₀,map_zero]
    rfl
  refine ⟨r,hr,hsub,k,S,hk,hk₀,he,rfl,?_,nativeOnePotential_contDiffOn _ ξ₀ r hη,
    nativeOnePotential_center _ ξ₀,hD₀,hgrad,?_⟩
  · intro ξ
    change nativeOnePotential (logOneForm k) ξ₀ ξ = _
    simpa only [logOneForm_apply] using nativeOnePotential_integral (logOneForm k) ξ₀ ξ
  · intro ξ hξ
    exact nativeOnePotential_extDeriv (logOneForm k) ξ₀ r hη hclosed hξ

end CannasHarness.Chapter28RegularOverlapGeneratingPotential
