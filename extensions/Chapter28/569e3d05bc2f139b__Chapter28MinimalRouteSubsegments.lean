import CannasHarness.Chapter28FinitePatchRoutes
import Mathlib.Topology.MetricSpace.Basic

/-! Exact subroute minimality and removal of zero edges from a chosen
minimum with least edge count. Patch injectivity is genuinely used. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section
open Set
namespace CannasHarness.Chapter28MinimalRouteSubsegments
open CannasHarness.Chapter28FinitePatchRoutes
variable {X I V : Type*} {K : I→Set X} [MetricSpace V] (f : X→V)

def IsMinimal {x y : X} (gamma : PatchRoute K x y) : Prop :=
  ∀delta : PatchRoute K x y,gamma.cost f≤delta.cost f

def HasMinimalEdges {x y : X} (gamma : PatchRoute K x y) : Prop :=
  ∀delta : PatchRoute K x y,IsMinimal f delta→gamma.labels.length≤delta.labels.length

def PositiveEdges : {x y : X}→PatchRoute K x y→Prop
  | _,_,.nil _ => True
  | x,_,.cons (y := a) _ _ _ tail => 0<dist (f x) (f a) ∧ PositiveEdges tail

variable {x a y : X} (i : I) (hx : x∈K i) (ha : a∈K i) (tail : PatchRoute K a y)

theorem minimal_tail (hm : IsMinimal f (.cons i hx ha tail)) : IsMinimal f tail := by
  intro delta
  have h := hm (.cons i hx ha delta)
  change dist (f x) (f a)+tail.cost f≤dist (f x) (f a)+delta.cost f at h
  linarith

theorem minimal_edges_tail (hm : IsMinimal f (.cons i hx ha tail))
    (he : HasMinimalEdges f (.cons i hx ha tail)) : HasMinimalEdges f tail := by
  intro delta hd
  have hcost : delta.cost f=tail.cost f :=
    le_antisymm (hd tail) (minimal_tail f i hx ha tail hm delta)
  have hd' : IsMinimal f (.cons i hx ha delta) := by
    intro sigma
    have h := hm sigma
    change dist (f x) (f a)+delta.cost f≤sigma.cost f
    rw [hcost]
    exact h
  have hlen := he (.cons i hx ha delta) hd'
  exact Nat.le_of_succ_le_succ hlen

variable (hInj : ∀i : I,Set.InjOn f (K i))
include hInj in
theorem minimal_minimal_edges_positive {x y : X} (gamma : PatchRoute K x y)
    (hm : IsMinimal f gamma) (he : HasMinimalEdges f gamma) : PositiveEdges f gamma := by
  induction gamma with
  | nil => trivial
  | @cons x a y i hx ha tail ih =>
    have ht := minimal_tail f i hx ha tail hm
    have hte := minimal_edges_tail f i hx ha tail hm he
    refine ⟨?_,ih ht hte⟩
    by_contra hpos
    have hzero : dist (f x) (f a)=0 := le_antisymm (le_of_not_gt hpos) dist_nonneg
    have hxa : x=a := hInj i hx ha (dist_eq_zero.mp hzero)
    subst a
    have ht' : IsMinimal f tail := by
      intro delta
      simpa only [PatchRoute.cost,dist_self,zero_add] using hm delta
    have hlen := he tail ht'
    exact Nat.not_succ_le_self tail.labels.length hlen

end CannasHarness.Chapter28MinimalRouteSubsegments
