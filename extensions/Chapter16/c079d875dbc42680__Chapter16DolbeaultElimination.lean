import CannasHarness.Chapter16MixedDbarDerivatives

/-! A genuine analytic elimination step for a closed(0,1) coefficient
system. All operators are actual real-Frechet bar-partials. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch16DolbeaultElimination
open Ch16MixedDbarDerivatives
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem smoothOn_diffAt (f : E → ℂ) {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (x : E) (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

/-- After an ACTUAL primitive has killed one coefficient, the residual
other coefficient is genuinely holomorphic in the eliminated variable.
This is not itself a multidimensional solution-existence theorem. -/
theorem eliminated_residual_zero (a b u : E → ℂ) {U : Set E} (hU : IsOpen U)
    (hu : ContDiffOn ℝ ∞ u U) (v w : E)
    (hPrimitive : ∀ x ∈ U, dbarAlong u w x = a x)
    (hClosed : ∀ x ∈ U, dbarAlong b w x = dbarAlong a v x)
    (x : E) (hx : x ∈ U) (hb : DifferentiableAt ℝ b x) :
    dbarAlong (fun y => b y - dbarAlong u v y) w x = 0 := by
  have huc := hu.contDiffAt (hU.mem_nhds hx)
  have hdv := smoothOn_diffAt _ hU (dbarAlong_smooth u hU hu v) x hx
  have hNear : dbarAlong u w =ᶠ[𝓝 x] a := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hPrimitive y hy
  rw [dbarAlong_sub b (dbarAlong u v) w x hb hdv,
    dbarAlong_comm u v w x huc,hClosed x hx,
    dbarAlong_of_eventuallyEq (dbarAlong u w) a v x hNear,sub_self]

/-- Closedness in all untouched directions survives the actual
subtraction of the primitive's bar-partial, by proved Schwarz symmetry. -/
theorem residual_closed (b c u : E → ℂ) {U : Set E} (hU : IsOpen U)
    (hb : ContDiffOn ℝ ∞ b U) (hc : ContDiffOn ℝ ∞ c U)
    (hu : ContDiffOn ℝ ∞ u U) (v w : E)
    (hClosed : ∀ x ∈ U, dbarAlong b w x = dbarAlong c v x)
    (x : E) (hx : x ∈ U) :
    dbarAlong (fun y => b y - dbarAlong u v y) w x =
      dbarAlong (fun y => c y - dbarAlong u w y) v x := by
  rw [dbarAlong_sub b (dbarAlong u v) w x (smoothOn_diffAt b hU hb x hx)
    (smoothOn_diffAt _ hU (dbarAlong_smooth u hU hu v) x hx),
    dbarAlong_sub c (dbarAlong u w) v x (smoothOn_diffAt c hU hc x hx)
    (smoothOn_diffAt _ hU (dbarAlong_smooth u hU hu w) x hx),hClosed x hx,
    dbarAlong_comm u v w x (hu.contDiffAt (hU.mem_nhds hx))]

#print axioms eliminated_residual_zero
#print axioms residual_closed
end CannasHarness.Smooth.Ch16DolbeaultElimination
