import CannasHarness.Chapter28FinitePatchRoutes
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Literal finite coordinate encoding and decoding of actual source
routes. This is used to construct the compact minimizing domain rather
than assuming that a shortest route exists. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section
open Set
open scoped BigOperators
namespace CannasHarness.Chapter28PatchRouteCoordinates
open CannasHarness.Chapter28FinitePatchRoutes
variable {X I V : Type*} {K : I→Set X}

def coordinateEdges (n : ℕ) (w : Fin n→I) (p : Fin (n+1)→X) : Prop :=
  ∀j : Fin n,p j.castSucc∈K (w j) ∧ p j.succ∈K (w j)

def coordinateCost [PseudoMetricSpace V] (f : X→V) (n : ℕ) (p : Fin (n+1)→X) : ℝ :=
  ∑j : Fin n,dist (f (p j.castSucc)) (f (p j.succ))

def routeOfCoordinates : (n : ℕ)→(w : Fin n→I)→(p : Fin (n+1)→X)→
    coordinateEdges (K := K) n w p→PatchRoute K (p 0) (p (Fin.last n))
  | 0,_,p,_ => .nil (p 0)
  | n+1,w,p,h => .cons (w 0) (h 0).1 (h 0).2
      (routeOfCoordinates n (fun j ↦ w j.succ) (fun j ↦ p j.succ) (fun j ↦ h j.succ))

variable [PseudoMetricSpace V] (f : X→V)

theorem routeOfCoordinates_cost (n : ℕ) (w : Fin n→I) (p : Fin (n+1)→X)
    (h : coordinateEdges (K := K) n w p) :
    (routeOfCoordinates n w p h).cost f=coordinateCost f n p := by
  induction n with
  | zero => simp [routeOfCoordinates,PatchRoute.cost,coordinateCost]
  | succ n ih =>
    simp only [routeOfCoordinates,PatchRoute.cost,coordinateCost,Fin.sum_univ_succ]
    exact congrArg (fun c : ℝ ↦ dist (f (p 0)) (f (p (Fin.succ 0)))+c)
      (ih (fun j ↦ w j.succ) (fun j ↦ p j.succ) (fun j ↦ h j.succ))

namespace PatchRoute
variable {x y : X}

def indices : {x y : X}→(gamma : PatchRoute K x y)→Fin gamma.labels.length→I
  | _,_,.nil _ => Fin.elim0
  | _,_,.cons i _ _ tail => Fin.cons i (indices tail)

def points : {x y : X}→(gamma : PatchRoute K x y)→Fin (gamma.labels.length+1)→X
  | x,_,.nil _ => fun _ ↦ x
  | x,_,.cons _ _ _ tail => Fin.cons x (points tail)

omit [PseudoMetricSpace V] in
theorem points_zero (gamma : PatchRoute K x y) : (points gamma) 0=x := by cases gamma <;> rfl

omit [PseudoMetricSpace V] in
theorem points_last (gamma : PatchRoute K x y) : (points gamma) (Fin.last gamma.labels.length)=y := by
  induction gamma with
  | nil => rfl
  | cons i hx hy tail ih => simpa only [points,PatchRoute.labels,List.length_cons,Fin.cons_last] using ih

omit [PseudoMetricSpace V] in
theorem points_coordinateEdges (gamma : PatchRoute K x y) :
    coordinateEdges (K := K) gamma.labels.length (indices gamma) (points gamma) := by
  induction gamma with
  | nil => intro j;exact Fin.elim0 j
  | @cons x a y i hx ha tail ih =>
    intro j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · change x∈K i ∧ (points tail) 0∈K i
      rw [points_zero]
      exact ⟨hx,ha⟩
    · change (points tail) k.castSucc∈K ((indices tail) k) ∧ (points tail) k.succ∈K ((indices tail) k)
      exact ih k

theorem points_coordinateCost (gamma : PatchRoute K x y) :
    coordinateCost f gamma.labels.length (points gamma)=gamma.cost f := by
  induction gamma with
  | nil => simp [coordinateCost,PatchRoute.cost,PatchRoute.labels]
  | @cons x a y i hx ha tail ih =>
    change (∑j : Fin (tail.labels.length+1),
      dist (f ((Fin.cons x (points tail) : Fin (tail.labels.length+2)→X) j.castSucc)) (f ((Fin.cons x (points tail) : Fin (tail.labels.length+2)→X) j.succ)))=
      dist (f x) (f a)+tail.cost f
    rw [Fin.sum_univ_succ]
    change dist (f x) (f ((points tail) 0))+coordinateCost f tail.labels.length (points tail)=
      dist (f x) (f a)+tail.cost f
    rw [points_zero,ih]

end PatchRoute
end CannasHarness.Chapter28PatchRouteCoordinates
