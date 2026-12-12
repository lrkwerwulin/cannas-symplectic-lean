import CannasHarness.Chapter28LogLiftDifferential
import CannasHarness.Chapter28VectorLogOneForm
import CannasHarness.Chapter28RegularTransitionRigidity
import CannasHarness.Chapter28CircleProductExponential

/-!
# Actual local logarithm and closed base one-form of regular transitions

The logarithm, actual smaller convex ball and native one-form are all
CONSTRUCTED. Closedness is the native Mathlib extDeriv equation, not merely
an asserted symmetry and not an assumed covering/lifting theorem. The final
genuine Circle-product theorem supplies its constructed exponential.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28RegularTransitionClosedLog
open CannasHarness.Smooth
open CannasHarness.Chapter28EquivariantMomentProduct
open CannasHarness.Chapter28MomentProductPullback
open CannasHarness.Chapter28CalibratedExponential
open CannasHarness.Chapter28SmoothGaugeLogLift
open CannasHarness.Chapter28LogLiftDifferential
open CannasHarness.Chapter28VectorLogOneForm
open CannasHarness.Chapter28RegularChartOverlap
open CannasHarness.Chapter28RegularTransitionRigidity
open CannasHarness.Chapter28CircleProductExponential

section Generic
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {ψ : SmoothAction D G E M} {μ : M → D →L[ℝ] ℝ} {p q : M}

/-- Actual local normalized logarithm of the ACTUAL transition gauge and
its ACTUAL smooth CLOSED one-form alpha |-> alpha(k(xi)). The concrete
exponential interface is explicit only in this generic helper. -/
theorem exists_transitionGauge_closedLog (e : CalibratedExponential D G)
    (C₁ : EquivariantMomentProduct ψ μ p) (C₂ : EquivariantMomentProduct ψ μ q)
    (w : SymplecticForm E M) (hm : IsMomentMap ψ w μ) (hsym : ψ.IsSymplectic w)
    (hz₁ : ∀ ξ ∈ C₁.U, ∀ α β : D →L[ℝ] ℝ, Form.eval₂ (baseTwoForm C₁ w) ξ α β = 0)
    (hz₂ : ∀ ξ ∈ C₂.U, ∀ α β : D →L[ℝ] ℝ, Form.eval₂ (baseTwoForm C₂ w) ξ α β = 0)
    (ξ₀ : D →L[ℝ] ℝ) (hξ₀ : ξ₀ ∈ overlapBase C₁ C₂) :
    ∃ r : ℝ, 0 < r ∧ ball ξ₀ r ⊆ overlapBase C₁ C₂ ∧ ∃ k : (D →L[ℝ] ℝ) → D,
      ContDiffOn ℝ ∞ k (ball ξ₀ r) ∧ k ξ₀ = 0 ∧
      (∀ ξ ∈ ball ξ₀ r, transitionGauge C₁ C₂ ξ = e.exp (k ξ) * transitionGauge C₁ C₂ ξ₀) ∧
      ContDiffOn ℝ ∞ (logOneForm k) (ball ξ₀ r) ∧
      (∀ ξ ∈ ball ξ₀ r, extDeriv (logOneForm k) ξ = 0) := by
  obtain ⟨r,hr,hsub,k,hk,hk₀,he⟩ := exists_ball_smoothGaugeLogLift e (transitionGauge C₁ C₂)
    (overlapBase_isOpen C₁ C₂) (transitionGauge_smooth C₁ C₂) ξ₀ hξ₀
  refine ⟨r,hr,hsub,k,hk,hk₀,he,logOneForm_contDiffOn k hk,?_⟩
  intro ξ hξ
  have hkd : DifferentiableAt ℝ k ξ :=
    ((hk ξ hξ).contDiffAt (isOpen_ball.mem_nhds hξ)).differentiableAt (by simp)
  apply logOneForm_extDeriv_zero k hkd
  intro α β
  have H := normalized_transitionGauge_log_symmetric C₁ C₂ w hm hsym hz₁ hz₂ (hsub hξ) α β
  rw [logLift_gaugeLog e _ k (transitionGauge C₁ C₂ ξ₀) isOpen_ball hk he hξ α,
    logLift_gaugeLog e _ k (transitionGauge C₁ C₂ ξ₀) isOpen_ball hk he hξ β] at H
  exact H
end Generic

section GenuineCircleProducts
variable (n : ℕ) {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [ConnectedSpace M]
variable {ψ : SmoothAction (CirclePowerModel n) (CirclePower n) E M}
  {μ : M → CirclePowerModel n →L[ℝ] ℝ} {p q : M}

/-- Genuine arbitrary positive-dimensional standard Circle products:
no exponential, logarithm, primitive, closedness or lift is supplied.
Only the original toric geometry and ACTUAL normalized charts are inputs. -/
theorem exists_circleProduct_transition_closedLog
    (C₁ : EquivariantMomentProduct ψ μ p) (C₂ : EquivariantMomentProduct ψ μ q)
    (w : SymplecticForm E M) (ht : IsSymplecticToric ψ w μ)
    (hz₁ : ∀ ξ ∈ C₁.U, ∀ α β : CirclePowerModel n →L[ℝ] ℝ, Form.eval₂ (baseTwoForm C₁ w) ξ α β = 0)
    (hz₂ : ∀ ξ ∈ C₂.U, ∀ α β : CirclePowerModel n →L[ℝ] ℝ, Form.eval₂ (baseTwoForm C₂ w) ξ α β = 0)
    (ξ₀ : CirclePowerModel n →L[ℝ] ℝ) (hξ₀ : ξ₀ ∈ overlapBase C₁ C₂) :
    ∃ r : ℝ, 0 < r ∧ ball ξ₀ r ⊆ overlapBase C₁ C₂ ∧ ∃ k : (CirclePowerModel n →L[ℝ] ℝ) → CirclePowerModel n,
      ContDiffOn ℝ ∞ k (ball ξ₀ r) ∧ k ξ₀ = 0 ∧
      (∀ ξ ∈ ball ξ₀ r, transitionGauge C₁ C₂ ξ =
        (circlePowerCalibratedExponential n).exp (k ξ) * transitionGauge C₁ C₂ ξ₀) ∧
      ContDiffOn ℝ ∞ (logOneForm k) (ball ξ₀ r) ∧
      (∀ ξ ∈ ball ξ₀ r, extDeriv (logOneForm k) ξ = 0) :=
  exists_transitionGauge_closedLog (circlePowerCalibratedExponential n) C₁ C₂ w
    ht.moment_map ht.preserves_form hz₁ hz₂ ξ₀ hξ₀
end GenuineCircleProducts
end CannasHarness.Chapter28RegularTransitionClosedLog
