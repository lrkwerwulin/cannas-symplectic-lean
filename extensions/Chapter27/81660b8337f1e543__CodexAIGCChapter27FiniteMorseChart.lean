import CannasHarness.CodexAIGCChapter27AutomaticMorseChart
import CannasHarness.CodexAIGCChapter27FiniteNormalDual

set_option autoImplicit false
set_option maxSynthPendingDepth 4
set_option synthInstance.maxHeartbeats 60000
set_option maxHeartbeats 400000
open Set MeasureTheory
namespace CannasHarness.Smooth.Ch27FiniteMorseChart
open Ch27SymmetricDualForms Ch27AveragedNormalForm Ch27DualChosenBranch
open Ch27AutomaticMorseChart Ch27FiniteNormalDual

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
local notation "SF" => (symmetricForms V : Type _)

/-- Finite-dimensional product quadratic normal form with actual half-Hessian,
using nondegeneracy rather than a supplied equivalence or segment integrals. -/
theorem exists_frechet_quadratic_chart_of_nondegenerate
    (f : E × V → ℝ) (P : E × V → Dual V) (H : E × V → SF)
    (u : E) (r L : ℝ) (hr : 0 < r) (hL : 0 ≤ L)
    (hnd : ∀ x : V, (∀ y : V, (H (u, 0) : Form V) x y = 0) → x = 0)
    (hLip : ∀ x ∈ Metric.ball (u, 0) r, ∀ y ∈ Metric.ball (u, 0) r,
      ‖H x - H y‖ ≤ L * ‖x - y‖)
    (hDer : ∀ x ∈ Metric.ball (u, 0) r, ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivAt (fun w ↦ f (x.1,w)) (P (x.1,t • x.2)) (t • x.2) ∧
      HasFDerivAt (fun w ↦ P (x.1,w)) (H (x.1,t • x.2) : Form V) (t • x.2))
    (hcrit : ∀ x : E × V, x ∈ Metric.ball (u, 0) r → P (x.1, 0) = 0) :
    ∃ e : OpenPartialHomeomorph (E × V) (E × V),
      (u, 0) ∈ e.target ∧ e.source ⊆ Metric.ball (u, 0) r ∧
      (∀ b : E, e (b, 0) = (b, 0)) ∧
      (∀ y ∈ e.target, (e.symm y).1 = y.1) ∧
      ∀ y ∈ e.target, f (e.symm y) - f (y.1, 0) =
        (((2⁻¹ : ℝ) • H (u, 0) : SF) : Form V) y.2 y.2 := by
  let S : SF := (2⁻¹ : ℝ) • H (u, 0)
  have hS : ∀ x : V, (∀ y : V, (S : Form V) x y = 0) → x = 0 := by
    intro x hx
    apply hnd x
    intro y
    have hy := hx y
    change ((2⁻¹ : ℝ) • (H (u, 0) : Form V)) x y = 0 at hy
    rw [smul_apply, smul_apply, smul_eq_mul] at hy
    exact (mul_eq_zero.mp hy).resolve_left (by norm_num)
  let D := normalDualEquiv (S : Form V) hS
  have hd (x y : V) : D x y = (S : Form V) x y := normalDualEquiv_apply _ _ x y
  have hD (x y : V) : D x y = D y x := by rw [hd, hd]; exact symmetric_apply V S x y
  have hc : S = center D hD := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    exact (hd x y).symm
  obtain ⟨e, ht, hs, hz, hb, hq⟩ :=
    exists_frechet_quadratic_chart_of_local_lipschitz f P H u r L hr hL D hD hc hLip hDer hcrit
  exact ⟨e, ht, hs, hz, hb, fun y hy ↦ (hq y hy).trans (hd y.2 y.2)⟩

end CannasHarness.Smooth.Ch27FiniteMorseChart
