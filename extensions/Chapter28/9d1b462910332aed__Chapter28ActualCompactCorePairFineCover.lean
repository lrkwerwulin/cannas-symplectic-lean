import CannasHarness.Chapter28ActualCompactCorePairLebesgue

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric
open scoped Topology
namespace CannasHarness.Chapter28ActualCompactCorePairFineCover
open CannasHarness.Chapter28ActualPhysicalRadialCover
open CannasHarness.Chapter28ActualCompactCorePairLebesgue

variable {ι V : Type} [NormedAddCommGroup V]
variable {P : Set V} {U : ι → Set V}

/-- A fine cut is wholly in its same literal parent. Inside the
actual range it sits in one compact coarse core. Each nonempty
attained pair gets one existing germ whose open domain contains
even the entire ambient fine intersection. -/
structure ActualPhysicalCompactCoreFineCover
    (B : ActualPhysicalLebesgueBallCover P U) (parent : ↥B.centers → ι)
    (W : ∀ i j : ↥B.centers, ↥(actualPhysicalCompactPairCore B i j) → Set V) where
  radius : ℝ
  pos : 0 < radius
  centers : Finset P
  owner : ↥centers → ↥B.centers
  covers : P ⊆ ⋃ i : ↥centers, ball (i.val.val : V) radius
  original : ∀ i : ↥centers, ball (i.val.val : V) radius ⊆ U (parent (owner i))
  inside_core : ∀ i : ↥centers, P ∩ ball (i.val.val : V) radius ⊆ actualPhysicalCompactCore B (owner i)
  pair_one_germ : ∀ i j : ↥centers,
    (P ∩ (ball (i.val.val : V) radius ∩ ball (j.val.val : V) radius)).Nonempty →
      ∃ q : ↥(actualPhysicalCompactPairCore B (owner i) (owner j)),
        ball (i.val.val : V) radius ∩ ball (j.val.val : V) radius ⊆ W (owner i) (owner j) q

def ActualPhysicalCompactCoreFineCover.window {B : ActualPhysicalLebesgueBallCover P U}
    {parent : ↥B.centers → ι}
    {W : ∀ i j : ↥B.centers, ↥(actualPhysicalCompactPairCore B i j) → Set V}
    (A : ActualPhysicalCompactCoreFineCover B parent W) (i : ↥A.centers) : Set V :=
  ball (i.val.val : V) A.radius

theorem exists_actualPhysicalCompactCoreFineCover
    (B : ActualPhysicalLebesgueBallCover P U) (hP : IsCompact P)
    (parent : ↥B.centers → ι)
    (hp : ∀ i : ↥B.centers, ball (i.val.val : V) (4*B.radius) ⊆ U (parent i))
    (W : ∀ i j : ↥B.centers, ↥(actualPhysicalCompactPairCore B i j) → Set V)
    (ho : ∀ i j q, IsOpen (W i j q)) (hq : ∀ i j q, q.val ∈ W i j q) :
    Nonempty (ActualPhysicalCompactCoreFineCover B parent W) := by
  classical
  obtain ⟨ε,hε,hL⟩ := exists_actualPhysicalCompactCorePairLebesgue B hP W ho hq
  let r := min (B.radius/2) (ε/4)
  have hr : 0 < r := lt_min (half_pos B.pos) (div_pos hε (by norm_num))
  have hrB : r ≤ B.radius/2 := min_le_left _ _
  have hrε : r ≤ ε/4 := min_le_right _ _
  have hBall : P ⊆ ⋃ x : P, ball (x : V) r :=
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self hr⟩
  obtain ⟨c,hc⟩ := hP.elim_finite_subcover (fun x : P ↦ ball (x : V) r) (fun _ ↦ isOpen_ball) hBall
  have hOwner (i : ↥c) : ∃ j : ↥B.centers, (i.val.val : V) ∈ B.window j :=
    mem_iUnion.mp (B.covers i.val.property)
  choose own hOwn using hOwner
  let Q (i : ↥c) : Set V := ball (i.val.val : V) r
  have hDist (i : ↥c) (x : V) (hx : x ∈ Q i) :
      dist x ((own i).val.val : V) < 2*B.radius := by
    have hxC := (dist_triangle x i.val.val (own i).val.val)
    have h₂ := mem_ball.mp (hOwn i)
    have h₁ := mem_ball.mp hx
    linarith only [hxC,h₁,h₂,hrB,B.pos]
  have hCore (i : ↥c) : P ∩ Q i ⊆ actualPhysicalCompactCore B (own i) :=
    fun x hx ↦ ⟨hx.1,mem_closedBall.mpr (hDist i x hx.2).le⟩
  refine ⟨⟨r,hr,c,own,?_,?_,hCore,?_⟩⟩
  · intro x hx
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hc hx)
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,hxz⟩
  · intro i x hx
    exact hp (own i) (mem_ball.mpr ((hDist i x hx).trans (by linarith only [B.pos])))
  · rintro i j ⟨x,hx,hi,hj⟩
    have hBoth : x ∈ actualPhysicalCompactPairCore B (own i) (own j) :=
      ⟨hCore i ⟨hx,hi⟩,hCore j ⟨hx,hj⟩⟩
    obtain ⟨q,hq⟩ := hL (own i) (own j) x hBoth
    refine ⟨q,fun y hy ↦ hq (mem_ball.mpr ?_)⟩
    have htri := dist_triangle y (i.val.val : V) x
    have hyi := mem_ball.mp (show y ∈ Q i from hy.1)
    have hxi := mem_ball.mp hi
    rw [dist_comm (i.val.val : V) x] at htri
    linarith only [htri,hyi,hxi,hrε,hε]

#print axioms exists_actualPhysicalCompactCoreFineCover
end CannasHarness.Chapter28ActualCompactCorePairFineCover
