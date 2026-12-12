import CannasHarness.Chapter28GaugeMomentProduct
import CannasHarness.Chapter28CircleProductAngleGauge

/-!
# Actual normalized equivariant moment coordinates for Circle products

For the ORIGINAL action and ORIGINAL moment at a native regular point of a
symplectic toric manifold, construct an actual smooth partial homeomorphism
from the FULL group times an ordinary convex moment ball. Its inverse is
smooth, its target is open and saturated, and its full original two-form
pullback has exactly the canonical mixed term, with NO remaining base form.
The genuine standard (n+1)-fold Mathlib Circle product is used throughout.
This is a regular-orbit local normal form, NOT general Delzant uniqueness,
NOT a chart on the entire global inverse image of the ball, and NOT an
unproved comparison of arbitrary compact tori with this concrete group.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CircleProductNormalizedMoment
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Chapter28EquivariantMomentProduct
open CannasHarness.Chapter28MomentProductDifferential
open CannasHarness.Chapter28MomentProductPullback
open CannasHarness.Chapter28MomentProductRestriction
open CannasHarness.Chapter28ActualLocalAngleGauge
open CannasHarness.Chapter28CircleProductExponential
open CannasHarness.Chapter28CircleProductAngleGauge
open CannasHarness.Chapter28GaugeMomentProduct
variable (n : ℕ) {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Native regular-orbit symplectic product coordinates, for every positive
finite number of genuine standard Circle factors, with the original
Hamiltonian convention i_{X#}omega=d<mu,X>. No product, section, primitive,
exponential existence, or gauge-solution assumption is supplied. -/
theorem exists_actual_circleProduct_normalizedMomentProduct
    (ψ : SmoothAction (CirclePowerModel n) (CirclePower n) E M)
    (w : SymplecticForm E M) (μ : M → CirclePowerModel n →L[ℝ] ℝ)
    (ht : IsSymplecticToric ψ w μ) (p : M)
    (hr : Function.Surjective (momentLinear (E := E) μ p)) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : EquivariantMomentProduct ψ μ p,
      C.U = ball (μ p) r ∧
      (∀ ξ ∈ C.U, ∀ α β : CirclePowerModel n →L[ℝ] ℝ,
        Form.eval₂ (baseTwoForm C w) ξ α β = 0) ∧
      (∀ (g : CirclePower n) (ξ : CirclePowerModel n →L[ℝ] ℝ), ξ ∈ C.U →
        ∀ u v : CirclePowerModel n × (CirclePowerModel n →L[ℝ] ℝ),
        productTwoForm C w (g,ξ) ![u,v] =
          v.2 (groupLog g u.1) - u.2 (groupLog g v.1)) := by
  obtain ⟨C,r,hpos,hsub,hh,hcenter,_,_,hzero⟩ :=
    exists_actual_circleProduct_angleGauge n ψ w μ ht p hr
  let h := actualAngleGauge C w (circlePowerCalibratedExponential n)
  let C0 := restrictBase C (ball (μ p) r) isOpen_ball hsub (mem_ball_self hpos)
  let N := gaugeMomentProduct C0 h hh hcenter
  have hz (ξ : CirclePowerModel n →L[ℝ] ℝ) (hξ : ξ ∈ N.U)
      (α β : CirclePowerModel n →L[ℝ] ℝ) :
      Form.eval₂ (baseTwoForm N w) ξ α β = 0 := by
    rw [gaugeMomentProduct_baseTwoForm]
    exact hzero ξ hξ α β
  refine ⟨r,hpos,N,rfl,hz,?_⟩
  intro g ξ hξ u v
  have H := product_pullback N w ht.moment_map ht.preserves_form g hξ u v
  rw [hz ξ hξ u.2 v.2,add_zero] at H
  exact H

end CannasHarness.Chapter28CircleProductNormalizedMoment
