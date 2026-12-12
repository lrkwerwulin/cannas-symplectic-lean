import CannasHarness.Chapter05LiteralStripPlaneExtension
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! The native norm-ball free-disk tangency used in the translation-arc
construction. Minimize the maximum of the source and image distances
from a nonfixed center. Closure vs. open disjointness ensures that
every closed-disk intersection lies on both boundaries. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05TangentFreePlaneDisk
open Set Metric Function
open Ch05LiteralStripPlaneExtension

theorem nonfixed_center_has_tangent_free_disk (f : Plane ≃ₜ Plane) (m : Plane) (hm : f m ≠ m) :
    ∃ (r : ℝ) (p : Plane), 0 < r ∧ r ≤ dist (f m) m ∧
      Disjoint (ball m r) (f '' closedBall m r) ∧
      Disjoint (closedBall m r) (f '' ball m r) ∧
      p ∈ sphere m r ∧ f p ∈ sphere m r := by
  let d := dist (f m) m
  let cost : Plane → ℝ := fun q => max (dist q m) (dist (f q) m)
  have hcont : Continuous cost :=
    (continuous_id.dist continuous_const).max (f.continuous.dist continuous_const)
  have hmB : m ∈ closedBall m d := by
    rw [mem_closedBall, dist_self]; exact dist_nonneg
  obtain ⟨p, hp, hmin⟩ := (isCompact_closedBall m d).exists_isMinOn ⟨m, hmB⟩ hcont.continuousOn
  let r := cost p
  have hcm : cost m = d := by
    change max (dist m m) (dist (f m) m) = dist (f m) m
    rw [dist_self, max_eq_right dist_nonneg]
  have hrle : r ≤ d := by
    have hcol : cost p ≤ cost m := hmin hmB
    rwa [hcm] at hcol
  have hpr : dist p m ≤ r := le_max_left _ _
  have hfpr : dist (f p) m ≤ r := le_max_right _ _
  have hr : 0 < r := by
    by_contra h
    have hle : r ≤ 0 := le_of_not_gt h
    have hp0 : p = m := dist_le_zero.mp (hpr.trans hle)
    have hfp0 : f p = m := dist_le_zero.mp (hfpr.trans hle)
    exact hm (hp0 ▸ hfp0)
  have hfree : Disjoint (ball m r) (f '' ball m r) := by
    rw [Set.disjoint_left]
    rintro _ hqx ⟨q, hq, rfl⟩
    have hqB : q ∈ closedBall m d := (mem_ball.mp hq).le.trans hrle
    exact (not_lt_of_ge (hmin hqB)) (max_lt (mem_ball.mp hq) (mem_ball.mp hqx))
  have hl : Disjoint (closedBall m r) (f '' ball m r) := by
    rw [← closure_ball m hr.ne']
    exact hfree.closure_left (f.isOpenMap _ isOpen_ball)
  have hR : Disjoint (ball m r) (f '' closedBall m r) := by
    rw [← closure_ball m hr.ne', f.image_closure]
    exact hfree.closure_right isOpen_ball
  have hp' : p ∈ closedBall m r := hpr
  have hfp' : f p ∈ closedBall m r := hfpr
  have hpN : p ∉ ball m r := fun h => Set.disjoint_left.mp hl hfp' ⟨p, h, rfl⟩
  have hfpN : f p ∉ ball m r := fun h => Set.disjoint_left.mp hR h ⟨p, hp', rfl⟩
  have hpS : p ∈ sphere m r := mem_sphere.mpr (le_antisymm hpr (le_of_not_gt hpN))
  have hfpS : f p ∈ sphere m r := mem_sphere.mpr (le_antisymm hfpr (le_of_not_gt hfpN))
  exact ⟨r, p, hr, hrle, hR, hl, hpS, hfpS⟩

#print axioms nonfixed_center_has_tangent_free_disk
end CannasHarness.Ch05TangentFreePlaneDisk
