import CannasHarness.Chapter28LogLiftDifferential
import Mathlib.Analysis.Calculus.MeanValue

/-! Compare ACTUAL smooth local lifts and generating potentials on one
common convex ball. No discreteness or global classification of periods is
assumed: the difference is proved constant and lies in the actual exp kernel. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28LocalLogChoiceRigidity
open CannasHarness.Chapter28CalibratedExponential
open CannasHarness.Chapter28LogLiftDifferential
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]

/-- Two actual smooth logs for the same actual h and the same fixed phase
differ by an ACTUAL constant kernel element throughout the common ball. -/
theorem logLift_difference_constant (e : CalibratedExponential D G)
    (h : (D →L[ℝ] ℝ) → G) (k₁ k₂ : (D →L[ℝ] ℝ) → D) (a : G)
    (ξ₀ : D →L[ℝ] ℝ) (r : ℝ) (hr : 0 < r)
    (hk₁ : ContDiffOn ℝ ∞ k₁ (ball ξ₀ r)) (hk₂ : ContDiffOn ℝ ∞ k₂ (ball ξ₀ r))
    (he₁ : ∀ ξ ∈ ball ξ₀ r, h ξ = e.exp (k₁ ξ)*a)
    (he₂ : ∀ ξ ∈ ball ξ₀ r, h ξ = e.exp (k₂ ξ)*a) :
    (∀ ξ ∈ ball ξ₀ r, k₁ ξ-k₂ ξ = k₁ ξ₀-k₂ ξ₀) ∧ e.exp (k₁ ξ₀-k₂ ξ₀) = 1 := by
  have hD (ξ : D →L[ℝ] ℝ) (hξ : ξ ∈ ball ξ₀ r) : fderiv ℝ k₁ ξ = fderiv ℝ k₂ ξ := by
    apply ContinuousLinearMap.ext
    intro α
    exact (logLift_gaugeLog e h k₁ a isOpen_ball hk₁ he₁ hξ α).symm.trans
      (logLift_gaugeLog e h k₂ a isOpen_ball hk₂ he₂ hξ α)
  have hd₁ : DifferentiableOn ℝ k₁ (ball ξ₀ r) := hk₁.differentiableOn (by simp)
  have hd₂ : DifferentiableOn ℝ k₂ (ball ξ₀ r) := hk₂.differentiableOn (by simp)
  have hdif (ξ : D →L[ℝ] ℝ) (hξ : ξ ∈ ball ξ₀ r) :
      fderiv ℝ (fun η ↦ k₁ η-k₂ η) ξ = fderiv ℝ (fun _ : D →L[ℝ] ℝ ↦ k₁ ξ₀-k₂ ξ₀) ξ := by
    rw [fderiv_fun_sub (hd₁.differentiableAt (isOpen_ball.mem_nhds hξ))
      (hd₂.differentiableAt (isOpen_ball.mem_nhds hξ)),hD ξ hξ,sub_self]
    exact (hasFDerivAt_const (k₁ ξ₀-k₂ ξ₀) ξ).fderiv.symm
  have H := isOpen_ball.eqOn_of_fderiv_eq (convex_ball ξ₀ r).isPreconnected
    (hd₁.sub hd₂) (differentiableOn_const (k₁ ξ₀-k₂ ξ₀)) hdif (mem_ball_self hr) rfl
  refine ⟨H,?_⟩
  have heq : e.exp (k₁ ξ₀) = e.exp (k₂ ξ₀) :=
    mul_right_cancel ((he₁ ξ₀ (mem_ball_self hr)).symm.trans (he₂ ξ₀ (mem_ball_self hr)))
  calc
    e.exp (k₁ ξ₀-k₂ ξ₀) = e.exp (k₁ ξ₀)*e.exp (-k₂ ξ₀) := by rw [sub_eq_add_neg,e.add]
    _ = e.exp (k₂ ξ₀)*e.exp (-k₂ ξ₀) := congrArg (fun g ↦ g*e.exp (-k₂ ξ₀)) heq
    _ = e.exp (k₂ ξ₀ + -k₂ ξ₀) := (e.add _ _).symm
    _ = 1 := by rw [add_neg_cancel,e.zero]

/-- Normalizing both actual lifts to zero at the same center removes the
entire local period ambiguity on the whole common convex ball. -/
theorem centered_logLifts_eqOn (e : CalibratedExponential D G)
    (h : (D →L[ℝ] ℝ) → G) (k₁ k₂ : (D →L[ℝ] ℝ) → D) (a : G)
    (ξ₀ : D →L[ℝ] ℝ) (r : ℝ) (hr : 0 < r)
    (hk₁ : ContDiffOn ℝ ∞ k₁ (ball ξ₀ r)) (hk₂ : ContDiffOn ℝ ∞ k₂ (ball ξ₀ r))
    (he₁ : ∀ ξ ∈ ball ξ₀ r, h ξ = e.exp (k₁ ξ)*a)
    (he₂ : ∀ ξ ∈ ball ξ₀ r, h ξ = e.exp (k₂ ξ)*a)
    (hz₁ : k₁ ξ₀ = 0) (hz₂ : k₂ ξ₀ = 0) : EqOn k₁ k₂ (ball ξ₀ r) := by
  have H := (logLift_difference_constant e h k₁ k₂ a ξ₀ r hr hk₁ hk₂ he₁ he₂).1
  intro ξ hξ
  have Hξ := H ξ hξ
  rw [hz₁,hz₂,sub_self] at Hξ
  exact sub_eq_zero.mp Hξ

/-- Two centered actual local logs AND their centered actual scalar
potentials agree on the same common convex ball. -/
theorem centered_log_potential_choices_eqOn (e : CalibratedExponential D G)
    (h : (D →L[ℝ] ℝ) → G) (k₁ k₂ : (D →L[ℝ] ℝ) → D) (a : G)
    (S T : (D →L[ℝ] ℝ) → ℝ) (ξ₀ : D →L[ℝ] ℝ) (r : ℝ) (hr : 0 < r)
    (hk₁ : ContDiffOn ℝ ∞ k₁ (ball ξ₀ r)) (hk₂ : ContDiffOn ℝ ∞ k₂ (ball ξ₀ r))
    (he₁ : ∀ ξ ∈ ball ξ₀ r, h ξ = e.exp (k₁ ξ)*a)
    (he₂ : ∀ ξ ∈ ball ξ₀ r, h ξ = e.exp (k₂ ξ)*a)
    (hz₁ : k₁ ξ₀ = 0) (hz₂ : k₂ ξ₀ = 0)
    (hS : ContDiffOn ℝ ∞ S (ball ξ₀ r)) (hT : ContDiffOn ℝ ∞ T (ball ξ₀ r))
    (hDS : ∀ ξ ∈ ball ξ₀ r, ∀ α : D →L[ℝ] ℝ, fderiv ℝ S ξ α = α (k₁ ξ))
    (hDT : ∀ ξ ∈ ball ξ₀ r, ∀ α : D →L[ℝ] ℝ, fderiv ℝ T ξ α = α (k₂ ξ))
    (hST : S ξ₀ = T ξ₀) : EqOn k₁ k₂ (ball ξ₀ r) ∧ EqOn S T (ball ξ₀ r) := by
  have H := centered_logLifts_eqOn e h k₁ k₂ a ξ₀ r hr hk₁ hk₂ he₁ he₂ hz₁ hz₂
  refine ⟨H,?_⟩
  apply isOpen_ball.eqOn_of_fderiv_eq (convex_ball ξ₀ r).isPreconnected
    (hS.differentiableOn (by simp)) (hT.differentiableOn (by simp)) _ (mem_ball_self hr) hST
  intro ξ hξ
  apply ContinuousLinearMap.ext
  intro α
  exact (hDS ξ hξ α).trans ((congrArg α (H hξ)).trans (hDT ξ hξ α).symm)

end CannasHarness.Chapter28LocalLogChoiceRigidity
