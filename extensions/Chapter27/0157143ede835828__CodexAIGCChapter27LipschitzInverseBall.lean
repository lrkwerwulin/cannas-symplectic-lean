import CannasHarness.CodexAIGCChapter27QuadraticStrictInverse
import CannasHarness.CodexAIGCChapter27QuantitativeSquare
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

set_option autoImplicit false
open Set Topology
namespace CannasHarness.Smooth.Ch27LipschitzInverseBall

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem exists_inverse_with_ball_bound
    (q : V →L[ℝ] V →L[ℝ] V) (d : V)
    (hl : ∀ w, q d w = w) (hr : ∀ w, q w d = w)
    (r : ℝ) (hpos : 0 < r) (hradius : 2 * ‖q‖ * r ≤ 1) :
    ∃ e : OpenPartialHomeomorph V V, d ∈ e.source ∧ d ∈ e.target ∧
      (∀ x, e x = q x x) ∧
      ∀ x ∈ e.target, ∀ y ∈ e.target, ‖e.symm x - e.symm y‖ ≤ ‖x - y‖ := by
  obtain ⟨e, hs, _, _, he, _⟩ :=
    Ch27QuadraticStrictInverse.exists_quadratic_openPartialHomeomorph q d hl hr
  let g := e.restrOpen (Metric.ball d r) Metric.isOpen_ball
  have hball : g.source = e.source ∩ Metric.ball d r :=
    e.restrOpen_source _ _
  have hg : d ∈ g.source := by
    rw [hball]
    exact ⟨hs, Metric.mem_ball_self hpos⟩
  have hq (x : V) : g x = q x x := he x
  have hgd : g d = d := (hq d).trans (hl d)
  refine ⟨g, hg, hgd ▸ g.mapsTo hg, hq, ?_⟩
  intro x hx y hy
  have mx : g.symm x ∈ Metric.ball d r := by
    have hm := g.symm.mapsTo hx
    change g.symm x ∈ g.source at hm
    rw [hball] at hm
    exact hm.2
  have my : g.symm y ∈ Metric.ball d r := by
    have hm := g.symm.mapsTo hy
    change g.symm y ∈ g.source at hm
    rw [hball] at hm
    exact hm.2
  have ex := (hq (g.symm x)).symm.trans (g.right_inv hx)
  have ey := (hq (g.symm y)).symm.trans (g.right_inv hy)
  have h := Ch27QuantitativeSquare.square_norm_antilipschitz q d hl hr r hradius
    (g.symm x) (g.symm y) (mem_ball_iff_norm.mp mx).le (mem_ball_iff_norm.mp my).le
  rwa [ex, ey] at h

end CannasHarness.Smooth.Ch27LipschitzInverseBall
