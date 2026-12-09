import CannasHarness.CodexAIGCChapter27LipschitzActionHomeomorph
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

set_option autoImplicit false
open Set Topology
namespace CannasHarness.Smooth.Ch27RestrictedQuadraticChart

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Restrict the actual fiber chart to the ball on which its quadratic identity
is known. The inverse then satisfies the same normal form on its true target. -/
theorem exists_restricted_quadratic_chart
    (f : E × V → ℝ) (Q : V → ℝ) (a : E × V → V →L[ℝ] V) (u : E)
    (r L : ℝ) (hr : 0 < r) (hL : 0 ≤ L)
    (ha : a (u, 0) = ContinuousLinearMap.id ℝ V)
    (hlip : ∀ x ∈ Metric.ball (u, 0) r, ∀ y ∈ Metric.ball (u, 0) r,
      ‖a x - a y‖ ≤ L * ‖x - y‖)
    (hquad : ∀ x ∈ Metric.ball (u, 0) r,
      f x - f (x.1, 0) = Q (a x x.2)) :
    ∃ e : OpenPartialHomeomorph (E × V) (E × V),
      (u, 0) ∈ e.target ∧ e.source ⊆ Metric.ball (u, 0) r ∧
      (∀ b : E, e (b, 0) = (b, 0)) ∧
      (∀ y ∈ e.target, (e.symm y).1 = y.1) ∧
      ∀ y ∈ e.target, f (e.symm y) - f (y.1, 0) = Q y.2 := by
  obtain ⟨e, hs, _, he, hz, _⟩ :=
    Ch27LipschitzActionHomeomorph.exists_actionChart a u r L hr hL ha hlip
  let g := e.restrOpen (Metric.ball (u, 0) r) Metric.isOpen_ball
  have hsrc : g.source = e.source ∩ Metric.ball (u, 0) r := e.restrOpen_source _ _
  have hsub : g.source ⊆ Metric.ball (u, 0) r := hsrc ▸ inter_subset_right
  have hc : (u, 0) ∈ g.source := by
    rw [hsrc]
    exact ⟨hs, Metric.mem_ball_self hr⟩
  have hgz (b : E) : g (b, 0) = (b, 0) := hz b
  have htarget : (u, 0) ∈ g.target := hgz u ▸ g.mapsTo hc
  have hcoords (y : E × V) (hy : y ∈ g.target) :
      ((g.symm y).1, a (g.symm y) (g.symm y).2) = y :=
    (he (g.symm y)).symm.trans (g.right_inv hy)
  refine ⟨g, htarget, hsub, hgz, ?_, ?_⟩
  · intro y hy
    have h := congrArg (fun z : E × V ↦ z.1) (hcoords y hy)
    exact h
  · intro y hy
    have h₁ := congrArg (fun z : E × V ↦ z.1) (hcoords y hy)
    have h₂ := congrArg (fun z : E × V ↦ z.2) (hcoords y hy)
    have h := hquad (g.symm y) (hsub (g.symm.mapsTo hy))
    change (g.symm y).1 = y.1 at h₁
    change a (g.symm y) (g.symm y).2 = y.2 at h₂
    simpa only [h₁, h₂] using h

end CannasHarness.Smooth.Ch27RestrictedQuadraticChart
