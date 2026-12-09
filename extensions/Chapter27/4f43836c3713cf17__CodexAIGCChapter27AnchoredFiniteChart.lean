import CannasHarness.CodexAIGCChapter27AnchoredFrechetChart
import CannasHarness.CodexAIGCChapter27FiniteNormalDual

set_option autoImplicit false
set_option maxSynthPendingDepth 4
open Set
namespace CannasHarness.Smooth.Ch27AnchoredFiniteChart
open Ch27SymmetricDualForms Ch27DualChosenBranch Ch27FiniteNormalDual
open Ch27AnchoredQuadraticChart Ch27AnchoredFrechetChart

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
local notation "SF" => (symmetricForms V : Type _)

def NormalNondegenerate (S : Form V) : Prop :=
  ∀ v : V, (∀ w : V, S v w = 0) → v = 0

noncomputable def halfQuadratic (S : Form V) (z : V) : ℝ := (2⁻¹ : ℝ) * S z z

theorem exists_anchored_finite_chart
    (f : E × V → ℝ) (P : E × V → Dual V) (H : E × V → SF)
    (u : E) (r L : ℝ) (hr : 0 < r) (hL : 0 ≤ L)
    (hn : NormalNondegenerate (H (u, 0) : Form V)) (data : NormalTaylorInputs f P H u r L) :
    Nonempty (AnchoredChart f (halfQuadratic (H (u,0) : Form V)) u (Metric.ball (u,0) r)) := by
  let S : SF := (2⁻¹ : ℝ) • H (u, 0)
  have hS : NormalNondegenerate (S : Form V) := by
    intro x hx
    apply hn x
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
  obtain ⟨e⟩ := exists_anchored_frechet_chart f P H u r L hr hL D hD hc data
  refine ⟨⟨e.toChart, e.center_source, e.center_target, e.source_subset, e.zero_fixed, e.base_preserved, ?_⟩⟩
  intro y hy
  rw [e.quadratic y hy, hd, halfQuadratic]
  change ((2⁻¹ : ℝ) • (H (u,0) : Form V)) y.2 y.2 = _
  rw [smul_apply, smul_apply, smul_eq_mul]

end CannasHarness.Smooth.Ch27AnchoredFiniteChart
