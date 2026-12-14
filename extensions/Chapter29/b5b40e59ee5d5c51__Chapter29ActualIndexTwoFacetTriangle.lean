import CannasHarness.Chapter29ActualPrimitiveFacetPresentation
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped BigOperators
namespace CannasHarness.Chapter29ActualIndexTwoFacetTriangle
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29FiniteFacetSupportPolar

def pairFn {X : Type} (a b : X) (i : Fin 2) : X := if i = 0 then a else b
def tripleFn {X : Type} (a b c : X) (i : Fin 3) : X :=
  if i = 0 then a else if i = 1 then b else c

def triangleRows : Fin 3 → Fin 2 → ℤ :=
  tripleFn (pairFn (-1) 0) (pairFn 0 (-1)) (pairFn 1 2)

def triangleBounds : Fin 3 → ℝ := tripleFn 0 0 1

abbrev Physical := (Fin 2 → ℝ) →L[ℝ] ℝ

def trianglePoint (x y : ℝ) : Physical :=
  x • ContinuousLinearMap.proj (R:=ℝ) (0 : Fin 2) +
    y • ContinuousLinearMap.proj (R:=ℝ) (1 : Fin 2)

theorem trianglePoint_apply (x y : ℝ) (v : Fin 2 → ℝ) :
    trianglePoint x y v = x * v 0 + y * v 1 := rfl

theorem trianglePoint_eval_row (x y : ℝ) (i : Fin 3) :
    trianglePoint x y (realRow (triangleRows i)) = tripleFn (-x) (-y) (x+2*y) i := by
  fin_cases i <;> norm_num [trianglePoint_apply,triangleRows,realRow,pairFn,tripleFn]
  all_goals ring

def triangleCarrier : Set Physical :=
  finiteHalfspacePolytope (realRow ∘ triangleRows) triangleBounds Finset.univ

/-- The triangle is a literal primitive presentation. Each inequality
has an actual point violating just that inequality. -/
def trianglePresentation : ActualPrimitiveFacetPresentation (Fin 2) (Fin 3) triangleCarrier where
  indices := Finset.univ
  rows := triangleRows
  bounds := triangleBounds
  carrier := rfl
  witness i _ := by
    let test : Fin 3 → Physical := tripleFn (trianglePoint (-1) 0) (trianglePoint 0 (-1)) (trianglePoint 2 0)
    refine ⟨test i,?_,?_⟩
    · fin_cases i <;> norm_num [test,trianglePoint_eval_row,triangleBounds,tripleFn]
    · intro j _ hji
      fin_cases i <;> fin_cases j <;>
        norm_num [test,trianglePoint_eval_row,triangleBounds,tripleFn] at *
  unitReadout i _ := by
    let d : Fin 3 → Fin 2 → ℤ := tripleFn (pairFn (-1) 0) (pairFn 0 (-1)) (pairFn 1 0)
    refine ⟨d i,?_⟩
    fin_cases i <;>
      norm_num [HasUnitReadout,Fin.sum_univ_two,triangleRows,d,tripleFn,pairFn]

theorem trianglePoint_mem (x y : ℝ) :
    trianglePoint x y ∈ triangleCarrier ↔ 0 ≤ x ∧ 0 ≤ y ∧ x+2*y ≤ 1 := by
  change (∀ i : Fin 3, i ∈ Finset.univ → trianglePoint x y (realRow (triangleRows i)) ≤ triangleBounds i) ↔ _
  constructor
  · intro h
    have h0 := h 0 (Finset.mem_univ _)
    have h1 := h 1 (Finset.mem_univ _)
    have h2 := h 2 (Finset.mem_univ _)
    norm_num [trianglePoint_eval_row,triangleBounds,tripleFn] at h0 h1 h2
    exact ⟨by linarith,by linarith,h2⟩
  · rintro ⟨hx,hy,h⟩ i _
    fin_cases i <;> norm_num [trianglePoint_eval_row,triangleBounds,tripleFn] <;> linarith

theorem trianglePoint_covers_covectors (q : Physical) :
    trianglePoint (q (pairFn 1 0)) (q (pairFn 0 1)) = q := by
  apply ContinuousLinearMap.ext
  intro v
  have h : v = v 0 • (pairFn (1 : ℝ) 0) + v 1 • (pairFn 0 1) := by
    funext i
    fin_cases i <;> simp [pairFn]
  rw [trianglePoint_apply]
  conv_rhs => rw [h,q.map_add,q.map_smul,q.map_smul]
  simp [mul_comm]

theorem triangleCarrier_compact : IsCompact triangleCarrier := by
  let S : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+2*p.2 ≤ 1}
  have hc : IsClosed S :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add (continuous_const.mul continuous_snd)) continuous_const))
  have hs : S ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1/2) := by
    rintro p ⟨h1,h2,h3⟩
    exact ⟨⟨h1,by linarith⟩,⟨h2,by linarith⟩⟩
  have hSgoal := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hc hs
  let F : ℝ × ℝ → Physical := fun p ↦ trianglePoint p.1 p.2
  have hF : Continuous F :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have hEq : F '' S = triangleCarrier := by
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact (trianglePoint_mem p.1 p.2).mpr hp
    · intro hq
      refine ⟨(q (pairFn 1 0),q (pairFn 0 1)),?_,trianglePoint_covers_covectors q⟩
      apply (trianglePoint_mem _ _).mp
      rwa [trianglePoint_covers_covectors]
  rw [← hEq]
  exact hSgoal.image hF

#print axioms trianglePresentation
#print axioms trianglePoint_mem
#print axioms trianglePoint_covers_covectors
#print axioms triangleCarrier_compact
end CannasHarness.Chapter29ActualIndexTwoFacetTriangle
