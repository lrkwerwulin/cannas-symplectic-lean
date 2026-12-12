import CannasHarness.Chapter28CompactPatchSegmentLift
import CannasHarness.Chapter28MinimalRouteSubsegments
import CannasHarness.Chapter28AffineCornerCost

/-! An ACTUALLY constructed globally minimum route cannot bend:
lift actual short pieces, put BOTH into a genuine common interior
patch, replace the corner, and compare to global minimality. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
namespace CannasHarness.Chapter28ActualMinimalRouteCorners
open CannasHarness.Chapter28FinitePatchRoutes
open CannasHarness.Chapter28MinimalRouteSubsegments
open CannasHarness.Chapter28CompactPatchSegmentLift
open CannasHarness.Chapter28AffineCornerCost
variable {X I V : Type*} [TopologicalSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (K : I→Set X) (hK : ∀i,IsCompact (K i))
  (f : X→V) (hf : Continuous f) (hInj : ∀i,Set.InjOn f (K i))
  (hConv : ∀i,Convex ℝ (f '' K i)) (hCover : ∀x : X,∃i,x∈interior (K i))

include hK hf hInj hConv hCover in
theorem actual_minimal_first_corner_triangle {x a b y : X} (i j : I)
    (hx : x∈K i) (ha : a∈K i) (ha' : a∈K j) (hb : b∈K j)
    (tail : PatchRoute K b y) (hm : IsMinimal f (.cons i hx ha (.cons j ha' hb tail))) :
    dist (f x) (f b)=dist (f x) (f a)+dist (f a) (f b) := by
  let gamma := compactPatchSegment f hf (K i) (hK i) (hInj i) (hConv i) a x ha hx
  let delta := compactPatchSegment f hf (K j) (hK j) (hInj j) (hConv j) a b ha' hb
  obtain ⟨k,hka⟩ := hCover a
  obtain ⟨t,ht0,ht1,hzt,hwt⟩ := exists_common_positive_path_time gamma delta
    (interior (K k)) isOpen_interior hka
  have ht : t∈Set.Icc (0 : ℝ) 1 := ⟨ht0.le,ht1.le⟩
  let z : X := gamma.extend t
  let w : X := delta.extend t
  have hz : z∈K i := by
    rw [show z=gamma ⟨t,ht⟩ from gamma.extend_apply ht]
    exact compactPatchSegment_mem f hf (K i) (hK i) (hInj i) (hConv i) a x ha hx _
  have hw : w∈K j := by
    rw [show w=delta ⟨t,ht⟩ from delta.extend_apply ht]
    exact compactPatchSegment_mem f hf (K j) (hK j) (hInj j) (hConv j) a b ha' hb _
  have hzK : z∈K k := interior_subset hzt
  have hwK : w∈K k := interior_subset hwt
  have hzg : f z=AffineMap.lineMap (f a) (f x) t := by
    rw [show z=gamma ⟨t,ht⟩ from gamma.extend_apply ht]
    exact compactPatchSegment_moment f hf (K i) (hK i) (hInj i) (hConv i) a x ha hx _
  have hwg : f w=AffineMap.lineMap (f a) (f b) t := by
    rw [show w=delta ⟨t,ht⟩ from delta.extend_apply ht]
    exact compactPatchSegment_moment f hf (K j) (hK j) (hInj j) (hConv j) a b ha' hb _
  let sigma : PatchRoute K x y := .cons i hx hz (.cons k hzK hwK (.cons j hw hb tail))
  have hcost := hm sigma
  dsimp only [sigma,PatchRoute.cost] at hcost
  have hcorner := corner_replacement_cost (f x) (f a) (f b) t ht0.le ht1.le
  rw [← hzg,← hwg] at hcorner
  have hmul : t*(dist (f x) (f a)+dist (f a) (f b))≤t*dist (f x) (f b) := by
    nlinarith [hcost,hcorner]
  exact le_antisymm (dist_triangle (f x) (f a) (f b)) ((mul_le_mul_iff_right₀ ht0).mp hmul)

def LocallyStraight : {x y : X}→PatchRoute K x y→Prop
  | _,_,.nil _ => True
  | x,_,.cons (y := a) _ _ _ tail =>
      (match tail with
        | .nil _ => True
        | .cons (y := b) _ _ _ _ => dist (f x) (f b)=dist (f x) (f a)+dist (f a) (f b)) ∧
      LocallyStraight tail

include hK hf hInj hConv hCover in
theorem actual_minimal_route_locally_straight {x y : X} (gamma : PatchRoute K x y)
    (hm : IsMinimal f gamma) : LocallyStraight K f gamma := by
  induction gamma with
  | nil => trivial
  | @cons x a y i hx ha tail ih =>
    refine ⟨?_,ih (minimal_tail f i hx ha tail hm)⟩
    cases tail with
    | nil => trivial
    | @cons a b y j ha' hb rest =>
      exact actual_minimal_first_corner_triangle K hK f hf hInj hConv hCover i j hx ha ha' hb rest hm

end CannasHarness.Chapter28ActualMinimalRouteCorners
