import CannasHarness.Chapter09NativeInverseCriterion
import Mathlib.Topology.MetricSpace.ProperSpace
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09FiniteNativeChartBalls
variable {E N : Type*}
  [NormedAddCommGroup E]
  [TopologicalSpace N] [ChartedSpace E N]

/-- A REAL native chart and three nested coordinate radii. All closed
outer-ball points lie inside the actual chart target. -/
structure BallData where
  center : N
  radius : ℝ
  radius_pos : 0 < radius
  outer_subset : Metric.closedBall ((chartAt E center) center) (3*radius) ⊆
    (chartAt E center).target

def small (d : BallData (E := E) (N := N)) : Set N :=
  (chartAt E d.center).source ∩
    (chartAt E d.center) ⁻¹' Metric.ball ((chartAt E d.center) d.center) d.radius

def coordinateDomain (d : BallData (E := E) (N := N)) : Set E :=
  Metric.ball ((chartAt E d.center) d.center) (2*d.radius)

def coordinateMap (d : BallData (E := E) (N := N)) (f : N → N) : E → E :=
  (chartAt E d.center) ∘ f ∘ (chartAt E d.center).symm

theorem small_open (d : BallData (E := E) (N := N)) : IsOpen (small d) :=
  (chartAt E d.center).isOpen_inter_preimage Metric.isOpen_ball

theorem center_small (d : BallData (E := E) (N := N)) : d.center ∈ small d :=
  ⟨mem_chart_source E d.center,by
    change dist ((chartAt E d.center) d.center) ((chartAt E d.center) d.center) < d.radius
    simpa only [dist_self] using d.radius_pos⟩

theorem coordinateDomain_subset (d : BallData (E := E) (N := N)) :
    coordinateDomain d ⊆ (chartAt E d.center).target := by
  intro x hx
  apply d.outer_subset
  have hx' : dist x ((chartAt E d.center) d.center) < 2*d.radius := hx
  change dist x ((chartAt E d.center) d.center) ≤ 3*d.radius
  linarith [d.radius_pos]

theorem small_coordinate_mem (d : BallData (E := E) (N := N)) (p : N) (hp : p ∈ small d) :
    (chartAt E d.center) p ∈ coordinateDomain d := by
  have hx : dist ((chartAt E d.center) p) ((chartAt E d.center) d.center) < d.radius := hp.2
  change dist ((chartAt E d.center) p) ((chartAt E d.center) d.center) < 2*d.radius
  linarith [d.radius_pos]

/-- Construct the actual nested chart ball at any original point. -/
theorem exists_ball_at (p : N) :
    ∃ d : BallData (E := E) (N := N), d.center = p := by
  obtain ⟨ε,hε,hSub⟩ := Metric.isOpen_iff.mp (chartAt E p).open_target
    ((chartAt E p) p) (mem_chart_target E p)
  have hOuter : Metric.closedBall ((chartAt E p) p) (3*(ε/4)) ⊆ (chartAt E p).target := by
    intro x hx
    apply hSub
    change dist x ((chartAt E p) p) < ε
    have hx' : dist x ((chartAt E p) p) ≤ 3*(ε/4) := hx
    linarith
  exact ⟨⟨p,ε/4,by positivity,hOuter⟩,rfl⟩

/-- Finite native coordinate-ball cover constructed from compactness, not
provided as an atlas witness. No nonempty/positive-dimension premise is used. -/
theorem exists_finite_cover [CompactSpace N] :
    ∃ D : Finset (BallData (E := E) (N := N)), ∀ p : N, ∃ d ∈ D, p ∈ small d := by
  classical
  choose d hd using (exists_ball_at (E := E) : ∀ p : N, ∃ d : BallData (E := E) (N := N), d.center=p)
  have hc : (univ : Set N) ⊆ ⋃ p : N, small (d p) := by
    intro p _
    refine mem_iUnion.mpr ⟨p,?_⟩
    have h := center_small (d p)
    rwa [hd p] at h
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun p : N => small (d p)) (fun p => small_open (d p)) hc
  refine ⟨s.image d,?_⟩
  intro p
  obtain ⟨q,hq,hp⟩ := mem_iUnion₂.mp (hs (mem_univ p))
  exact ⟨d q,Finset.mem_image.mpr ⟨q,hq,rfl⟩,hp⟩

#print axioms small_open
#print axioms coordinateDomain_subset
#print axioms small_coordinate_mem
#print axioms exists_ball_at
#print axioms exists_finite_cover
end CannasHarness.Smooth.Ch09FiniteNativeChartBalls
