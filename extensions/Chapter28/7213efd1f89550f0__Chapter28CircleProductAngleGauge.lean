import CannasHarness.Chapter28CircleProductExponential
import CannasHarness.Chapter28ActualLocalAngleGauge

/-!
# Actual angle gauge for genuine positive-dimensional Circle products

The calibrated exponential is CONSTRUCTED on the literal standard
(n+1)-fold Mathlib Circle product. The theorem has no extra exponential,
local group coordinate, primitive or gauge-solution assumption.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CircleProductAngleGauge
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Chapter28EquivariantMomentProduct
open CannasHarness.Chapter28MomentGaugeLaw
open CannasHarness.Chapter28MomentProductRestriction
open CannasHarness.Chapter28ActualLocalAngleGauge
open CannasHarness.Chapter28CircleProductExponential
variable (n : ℕ) {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- An actual smooth moment section with zero original two-form pullback,
obtained by a CONSTRUCTED actual period-calibrated torus-valued gauge.
Scope is this genuine arbitrary finite Circle-product group, not an
unproved identification of all compact tori with that model. -/
theorem exists_actual_circleProduct_angleGauge
    (ψ : SmoothAction (CirclePowerModel n) (CirclePower n) E M)
    (w : SymplecticForm E M) (μ : M → CirclePowerModel n →L[ℝ] ℝ)
    (ht : IsSymplecticToric ψ w μ) (p : M)
    (hr : Function.Surjective (momentLinear (E := E) μ p)) :
    ∃ C : EquivariantMomentProduct ψ μ p, ∃ r : ℝ,
      0 < r ∧ ball (μ p) r ⊆ C.U ∧
      let h := actualAngleGauge C w (circlePowerCalibratedExponential n)
      ContMDiffOn 𝓘(ℝ,CirclePowerModel n →L[ℝ] ℝ) 𝓘(ℝ,CirclePowerModel n) ∞ h (ball (μ p) r) ∧
      h (μ p) = 1 ∧
      ContMDiffOn 𝓘(ℝ,CirclePowerModel n →L[ℝ] ℝ) 𝓘(ℝ,E) ∞ (gaugeSection C h) (ball (μ p) r) ∧
      (∀ ξ ∈ ball (μ p) r, μ (gaugeSection C h ξ) = ξ) ∧
      (∀ ξ ∈ ball (μ p) r, ∀ α β : CirclePowerModel n →L[ℝ] ℝ,
        Form.eval₂ (Form.pullback (gaugeSection C h) w.form) ξ α β = 0) := by
  obtain ⟨C⟩ := exists_equivariantMomentProduct ψ w μ ht p hr
  obtain ⟨r,hpos,hsub,hh,hcenter,hzero⟩ := exists_actualAngleGauge C w ht.moment_map ht.preserves_form
    (circlePowerCalibratedExponential n)
  let h := actualAngleGauge C w (circlePowerCalibratedExponential n)
  let C0 := restrictBase C (ball (μ p) r) isOpen_ball hsub (mem_ball_self hpos)
  have hs : ContMDiffOn 𝓘(ℝ,CirclePowerModel n →L[ℝ] ℝ) 𝓘(ℝ,E) ∞
      (gaugeSection C h) (ball (μ p) r) := gaugeSection_contMDiffOn C0 h hh
  exact ⟨C,r,hpos,hsub,hh,hcenter,hs,fun _ hξ ↦ gaugeSection_moment C h (hsub hξ),hzero⟩

end CannasHarness.Chapter28CircleProductAngleGauge
