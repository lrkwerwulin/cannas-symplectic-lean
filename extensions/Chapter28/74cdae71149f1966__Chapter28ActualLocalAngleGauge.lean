import CannasHarness.Chapter28CalibratedExponential
import CannasHarness.Chapter28AnglePotential
import CannasHarness.Chapter28MomentProductRestriction

/-!
# Constructed actual local angle gauge from the true integral primitive

This generic construction explicitly takes an ACTUAL checked calibrated
exponential. That extra interface is NOT silently assumed for arbitrary
compact Lie groups. Concrete genuine Circle-product exponentials are
constructed separately, yielding an unconditional scoped torus milestone.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualLocalAngleGauge
open CannasHarness.Smooth
open CannasHarness.Chapter28EquivariantMomentProduct
open CannasHarness.Chapter28MomentProductPullback
open CannasHarness.Chapter28MomentGaugeLaw
open CannasHarness.Chapter28MomentProductDifferential
open CannasHarness.Chapter28MomentProductRestriction
open CannasHarness.Chapter28MomentBasePrimitive
open CannasHarness.Chapter28AnglePotential
open CannasHarness.Chapter28CalibratedExponential
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {ψ : SmoothAction D G E M} {μ : M → D →L[ℝ] ℝ} {p : M}
local notation "IB" => 𝓘(ℝ,D →L[ℝ] ℝ)
local notation "IG" => 𝓘(ℝ,D)

/-- The gauge is an ACTUAL group-valued function defined by the negative
true integral primitive and the concrete exponential. -/
def actualAngleGauge (C : EquivariantMomentProduct ψ μ p) (w : SymplecticForm E M)
    (e : CalibratedExponential D G) : (D →L[ℝ] ℝ) → G :=
  e.exp ∘ negativeDualPotential (momentBasePrimitive C w (μ p))

/-- Existence of an actual smooth angle gauge and an actual Lagrangian
moment section on a smaller convex open ball, fixing the original center.
No gauge solving an equation or primitive is supplied as a hypothesis. -/
theorem exists_actualAngleGauge (C : EquivariantMomentProduct ψ μ p)
    (w : SymplecticForm E M) (hm : IsMomentMap ψ w μ) (hsym : ψ.IsSymplectic w)
    (e : CalibratedExponential D G) :
    ∃ r : ℝ, 0 < r ∧ ball (μ p) r ⊆ C.U ∧
      ContMDiffOn IB IG ∞ (actualAngleGauge C w e) (ball (μ p) r) ∧
      actualAngleGauge C w e (μ p) = 1 ∧
      ∀ ξ ∈ ball (μ p) r, ∀ α β : D →L[ℝ] ℝ,
        Form.eval₂ (Form.pullback (gaugeSection C (actualAngleGauge C w e)) w.form) ξ α β = 0 := by
  obtain ⟨r,hr,hsub,hP,hexact,hcenter⟩ := exists_ball_momentBasePrimitive C w (μ p) C.base_center
  let V := ball (μ p) r
  let P := momentBasePrimitive C w (μ p)
  let k := negativeDualPotential P
  let h := actualAngleGauge C w e
  have hK : ContDiffOn ℝ ∞ k V := negativeDualPotential_contDiffOn P hP
  have hh : ContMDiffOn IB IG ∞ h V := e.smooth.comp_contMDiffOn hK.contMDiffOn
  have h0 : h (μ p) = 1 := by
    change e.exp ((nativeBidual (D := D)).symm (-P (μ p))) = 1
    have hpz : (-P (μ p) : (D →L[ℝ] ℝ) →L[ℝ] ℝ) = 0 := by
      apply ContinuousLinearMap.ext
      intro α
      have hz := congrArg (fun A : (D →L[ℝ] ℝ) →L[ℝ] ℝ ↦ A α) hcenter
      change P (μ p) α = 0 at hz
      change -(P (μ p) α) = 0
      rw [hz,neg_zero]
    have hkz : (nativeBidual (D := D)).symm (-P (μ p)) = 0 :=
      (congrArg (nativeBidual (D := D)).symm hpz).trans (map_zero _)
    exact (congrArg e.exp hkz).trans e.zero
  have hlog {ξ : D →L[ℝ] ℝ} (hξ : ξ ∈ V) (α : D →L[ℝ] ℝ) :
      gaugeLog h ξ α = fderiv ℝ k ξ α := by
    have hkAt : DifferentiableAt ℝ k ξ :=
      ((hK ξ hξ).contDiffAt (isOpen_ball.mem_nhds hξ)).differentiableAt (by simp)
    have hc := mfderiv_comp (f := k) (g := e.exp) ξ
      (e.smooth.mdifferentiableAt (by simp)) hkAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv] at hc
    have H := congrArg (fun T : (D →L[ℝ] ℝ) →L[ℝ] D ↦ T α) hc
    change (show (D →L[ℝ] ℝ) →L[ℝ] D from mfderiv IB IG h ξ) α =
      (exponentialDifferential e (k ξ)) (fderiv ℝ k ξ α) at H
    exact (congrArg (groupLog (e.exp (k ξ))) H).trans (exponential_groupLog e _ _)
  let C0 := restrictBase C V isOpen_ball hsub (mem_ball_self hr)
  refine ⟨r,hr,hsub,hh,h0,?_⟩
  intro ξ hξ α β
  have hPat : DifferentiableAt ℝ P ξ :=
    ((hP ξ hξ).contDiffAt (isOpen_ball.mem_nhds hξ)).differentiableAt (by simp)
  have hpair (a b : D →L[ℝ] ℝ) : b (gaugeLog h ξ a) = -(fderiv ℝ P ξ a b) :=
    (congrArg b (hlog hξ a)).trans (negativeDualPotential_fderiv_apply P hPat a b)
  have H := gaugeSection_pullback C0 w hm hsym h hh hξ α β
  change Form.eval₂ (Form.pullback (gaugeSection C h) w.form) ξ α β =
    β (gaugeLog h ξ α) - α (gaugeLog h ξ β) + Form.eval₂ (baseTwoForm C w) ξ α β at H
  rw [hpair α β,hpair β α] at H
  have he := hexact ξ hξ α β
  linarith

end CannasHarness.Chapter28ActualLocalAngleGauge
