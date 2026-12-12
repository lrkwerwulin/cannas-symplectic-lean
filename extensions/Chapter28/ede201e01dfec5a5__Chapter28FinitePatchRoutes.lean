import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual finite routes through prescribed patches, not assumed paths.
Repeated patch labels can be erased with non-increasing Euclidean cost;
normalization gives a genuinely uniform finite number of edges. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section
open Set
namespace CannasHarness.Chapter28FinitePatchRoutes
variable {X I V : Type*}

inductive PatchRoute (K : I→Set X) : X→X→Type _
  | nil (x : X) : PatchRoute K x x
  | cons {x y z : X} (i : I) (hx : x∈K i) (hy : y∈K i)
      (tail : PatchRoute K y z) : PatchRoute K x z

namespace PatchRoute
variable {K : I→Set X} {x y z : X}

def labels : {x y : X}→PatchRoute K x y→List I
  | _,_,.nil _ => []
  | _,_,.cons i _ _ tail => i::labels tail

def append : {x y z : X}→PatchRoute K x y→PatchRoute K y z→PatchRoute K x z
  | _,_,_,.nil _,delta => delta
  | _,_,_,.cons i hx hy tail,delta => .cons i hx hy (append tail delta)

def cost [PseudoMetricSpace V] (f : X→V) : {x y : X}→PatchRoute K x y→ℝ
  | _,_,.nil _ => 0
  | x,_,.cons (y := a) _ _ _ tail => dist (f x) (f a)+cost f tail

variable [PseudoMetricSpace V] (f : X→V)

theorem cost_nonneg (gamma : PatchRoute K x y) : 0≤gamma.cost f := by
  induction gamma with
  | nil => simp [cost]
  | cons _ _ _ _ ih => exact add_nonneg dist_nonneg ih

theorem cost_append (gamma : PatchRoute K x y) (delta : PatchRoute K y z) :
    (gamma.append delta).cost f=gamma.cost f+delta.cost f := by
  induction gamma with
  | nil => simp [append,cost]
  | cons i hx hy tail ih => simp only [append,cost,ih,add_assoc]

theorem chord_le_cost (gamma : PatchRoute K x y) : dist (f x) (f y)≤gamma.cost f := by
  induction gamma with
  | nil => simp [cost]
  | @cons x a y i hx ha tail ih =>
    change dist (f x) (f y)≤dist (f x) (f a)+cost f tail
    linarith [dist_triangle (f x) (f a) (f y)]

theorem split_at_label (gamma : PatchRoute K x y) (i : I)
    (hn : gamma.labels.Nodup) (hi : i∈gamma.labels) :
    ∃(a b : X) (preRoute : PatchRoute K x a) (sufRoute : PatchRoute K b y),
      a∈K i ∧ b∈K i ∧
      gamma.cost f=preRoute.cost f+dist (f a) (f b)+sufRoute.cost f ∧
      sufRoute.labels.Nodup ∧ i∉sufRoute.labels := by
  induction gamma with
  | nil x => simp [labels] at hi
  | @cons x a y j hx ha tail ih =>
    obtain ⟨hj,hnt⟩ := List.nodup_cons.mp hn
    by_cases hji : j=i
    · subst j
      exact ⟨x,a,.nil x,tail,hx,ha,by simp [cost],hnt,hj⟩
    · have hit : i∈tail.labels := (List.mem_cons.mp hi).resolve_left (Ne.symm hji)
      obtain ⟨b,c,pre,suf,hb,hc,hcost,hsuf,hnot⟩ := ih hnt hit
      refine ⟨b,c,.cons j hx ha pre,suf,hb,hc,?_,hsuf,hnot⟩
      simp only [cost]
      rw [hcost]
      ring

/-- Actual loop-erasure by repeated PATCH, not merely repeated source
vertices. Thus the bound is the number of finite patches, independent
of the original route and its cost. -/
theorem exists_nodup_cost_le (gamma : PatchRoute K x y) :
    ∃delta : PatchRoute K x y,delta.labels.Nodup ∧ delta.cost f≤gamma.cost f := by
  classical
  induction gamma with
  | nil x => exact ⟨.nil x,by simp [labels],le_rfl⟩
  | @cons x a y i hx ha tail ih =>
    obtain ⟨delta,hn,hd⟩ := ih
    by_cases hi : i∈delta.labels
    · obtain ⟨b,c,pre,suf,hb,hc,hcost,hsuf,hnot⟩ := split_at_label f delta i hn hi
      refine ⟨.cons i hx hc suf,List.nodup_cons.mpr ⟨hnot,hsuf⟩,?_⟩
      have h1 := dist_triangle (f x) (f b) (f c)
      have h2 := dist_triangle (f x) (f a) (f b)
      have h3 := chord_le_cost f pre
      change dist (f x) (f c)+suf.cost f≤dist (f x) (f a)+tail.cost f
      linarith
    · refine ⟨.cons i hx ha delta,List.nodup_cons.mpr ⟨hi,hn⟩,?_⟩
      change dist (f x) (f a)+delta.cost f≤dist (f x) (f a)+tail.cost f
      linarith

theorem exists_bounded_cost_le [Fintype I] (gamma : PatchRoute K x y) :
    ∃delta : PatchRoute K x y,delta.labels.length≤Fintype.card I ∧ delta.cost f≤gamma.cost f := by
  obtain ⟨delta,hn,hcost⟩ := exists_nodup_cost_le f gamma
  exact ⟨delta,hn.length_le_card,hcost⟩

end PatchRoute
end CannasHarness.Chapter28FinitePatchRoutes
