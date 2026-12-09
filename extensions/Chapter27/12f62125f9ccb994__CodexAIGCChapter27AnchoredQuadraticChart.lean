import CannasHarness.CodexAIGCChapter27LipschitzActionHomeomorph
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

set_option autoImplicit false
open Set Topology
namespace CannasHarness.Smooth.Ch27AnchoredQuadraticChart

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A base-preserving quadratic chart anchored at its actual source and target center. -/
structure AnchoredChart (f : E × V → ℝ) (Q : V → ℝ) (u : E) (S : Set (E × V)) where
  toChart : OpenPartialHomeomorph (E × V) (E × V)
  center_source : (u, 0) ∈ toChart.source
  center_target : (u, 0) ∈ toChart.target
  source_subset : toChart.source ⊆ S
  zero_fixed : ∀ b : E, toChart (b, 0) = (b, 0)
  base_preserved : ∀ y ∈ toChart.target, (toChart.symm y).1 = y.1
  quadratic : ∀ y ∈ toChart.target, f (toChart.symm y) - f (y.1, 0) = Q y.2

omit [NormedSpace ℝ E] [CompleteSpace E] [NormedSpace ℝ V] [CompleteSpace V] in
theorem AnchoredChart.mono {f : E × V → ℝ} {Q : V → ℝ} {u : E} {S T : Set (E × V)}
    (h : AnchoredChart f Q u S) (hst : S ⊆ T) : Nonempty (AnchoredChart f Q u T) :=
  ⟨⟨h.toChart, h.center_source, h.center_target, h.source_subset.trans hst,
    h.zero_fixed, h.base_preserved, h.quadratic⟩⟩

omit [NormedSpace ℝ E] [CompleteSpace E] [NormedSpace ℝ V] [CompleteSpace V] in
theorem AnchoredChart.symm_center {f : E × V → ℝ} {Q : V → ℝ} {u : E} {S : Set (E × V)}
    (h : AnchoredChart f Q u S) : h.toChart.symm (u,0) = (u,0) := by
  calc
    _ = h.toChart.symm (h.toChart (u,0)) := congrArg h.toChart.symm (h.zero_fixed u).symm
    _ = _ := h.toChart.left_inv h.center_source

/-- Restrict the actual fiber chart to the ball on which its quadratic identity
is known. The inverse then satisfies the same normal form on its true target. -/
theorem exists_anchored_restricted_chart
    (f : E × V → ℝ) (Q : V → ℝ) (a : E × V → V →L[ℝ] V) (u : E)
    (r L : ℝ) (hr : 0 < r) (hL : 0 ≤ L)
    (ha : a (u, 0) = ContinuousLinearMap.id ℝ V)
    (hlip : ∀ x ∈ Metric.ball (u, 0) r, ∀ y ∈ Metric.ball (u, 0) r,
      ‖a x - a y‖ ≤ L * ‖x - y‖)
    (hquad : ∀ x ∈ Metric.ball (u, 0) r,
      f x - f (x.1, 0) = Q (a x x.2)) :
    Nonempty (AnchoredChart f Q u (Metric.ball (u,0) r)) := by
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
  refine ⟨⟨g, hc, htarget, hsub, hgz, ?_, ?_⟩⟩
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

end CannasHarness.Smooth.Ch27AnchoredQuadraticChart
