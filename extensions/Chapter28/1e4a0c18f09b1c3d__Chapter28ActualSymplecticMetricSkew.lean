import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
namespace CannasHarness.Chapter28ActualSymplecticMetricSkew

variable {E:Type} [AddCommGroup E] [Module ℝ E]

/-- A positive real bilinear form has no radical on either slot. -/
theorem actualPositiveMetric_nondegenerate (g:BilinForm ℝ E)
    (hg:∀x:E,x≠0→0<g x x) : g.Nondegenerate := by
  refine ⟨?_,?_⟩
  · intro x hx
    by_contra hx'
    exact (ne_of_gt (hg x hx')) (hx x)
  · intro x hx
    by_contra hx'
    exact (ne_of_gt (hg x hx')) (hx x)

variable [FiniteDimensional ℝ E]

/-- Raise the first slot of the original symplectic pairing using
the actual positive metric on the same real vector space. -/
def actualMetricSkewOperator (g B:BilinForm ℝ E) (hg:g.Nondegenerate) : E→ₗ[ℝ]E :=
  (g.toDual hg).symm.toLinearMap.comp B

theorem actualMetricSkewOperator_eval (g B:BilinForm ℝ E) (hg:g.Nondegenerate) (x y:E) :
    g (actualMetricSkewOperator g B hg x) y=B x y :=
  congrArg (fun f:Module.Dual ℝ E↦f y) ((g.toDual hg).apply_symm_apply (B x))

theorem actualMetricSkewOperator_skew (g B:BilinForm ℝ E) (hg:g.Nondegenerate)
    (hSym:∀x y:E,g x y=g y x) (hAlt:B.IsAlt) (x y:E) :
    g (actualMetricSkewOperator g B hg x) y= -g x (actualMetricSkewOperator g B hg y) := by
  rw [actualMetricSkewOperator_eval,hSym x (actualMetricSkewOperator g B hg y),
    actualMetricSkewOperator_eval,hAlt.neg_eq]

theorem actualMetricSkewOperator_injective (g B:BilinForm ℝ E) (hg:g.Nondegenerate)
    (hB:B.Nondegenerate) : Injective (actualMetricSkewOperator g B hg) := by
  intro x y h
  apply (B.toDual hB).injective
  calc
    B x=g.toDual hg (actualMetricSkewOperator g B hg x) := ((g.toDual hg).apply_symm_apply (B x)).symm
    _=g.toDual hg (actualMetricSkewOperator g B hg y) := congrArg (g.toDual hg) h
    _=B y := (g.toDual hg).apply_symm_apply (B y)

/-- Invariance of both genuine pairings forces the exact raised
operator to commute with the whole actual real representation. -/
theorem actualMetricSkewOperator_commutes (g B:BilinForm ℝ E) (hg:g.Nondegenerate)
    (R:E≃ₗ[ℝ]E) (hG:∀x y:E,g (R x) (R y)=g x y) (hB:∀x y:E,B (R x) (R y)=B x y) (x:E) :
    actualMetricSkewOperator g B hg (R x)=R (actualMetricSkewOperator g B hg x) := by
  apply (g.toDual hg).injective
  apply LinearMap.ext
  intro y
  obtain ⟨z,rfl⟩ := R.surjective y
  change g (actualMetricSkewOperator g B hg (R x)) (R z)=g (R (actualMetricSkewOperator g B hg x)) (R z)
  rw [hG,actualMetricSkewOperator_eval,actualMetricSkewOperator_eval,hB]

omit [FiniteDimensional ℝ E] in
/-- The actual positive symmetric operator for polar normalization,
with the sign fixed by raising the FIRST slot of the skew pairing. -/
def actualSkewPositiveSquare (A:E→ₗ[ℝ]E) : E→ₗ[ℝ]E := -A.comp A

omit [FiniteDimensional ℝ E] in
theorem actualSkewPositiveSquare_pair (g:BilinForm ℝ E) (A:E→ₗ[ℝ]E)
    (hA:∀x y:E,g (A x) y= -g x (A y)) (x y:E) :
    g (actualSkewPositiveSquare A x) y=g (A x) (A y) := by
  change g (-(A (A x))) y=g (A x) (A y)
  rw [map_neg,LinearMap.neg_apply,hA,neg_neg]

omit [FiniteDimensional ℝ E] in
theorem actualSkewPositiveSquare_properties (g:BilinForm ℝ E) (A:E→ₗ[ℝ]E)
    (hG:∀x y:E,g x y=g y x) (hg:∀x:E,x≠0→0<g x x) (hAi:Injective A)
    (hA:∀x y:E,g (A x) y= -g x (A y)) :
    let T := actualSkewPositiveSquare A
    (∀x y:E,g (T x) y=g x (T y)) ∧ ∀x:E,x≠0→0<g (T x) x := by
  let T := actualSkewPositiveSquare A
  constructor
  · intro x y
    change g (T x) y=g x (T y)
    rw [hG x (T y),actualSkewPositiveSquare_pair g A hA,actualSkewPositiveSquare_pair g A hA,hG (A x) (A y)]
  · intro x hx
    change 0<g (T x) x
    rw [actualSkewPositiveSquare_pair g A hA]
    exact hg (A x) (fun h↦hx (hAi (h.trans A.map_zero.symm)))

omit [FiniteDimensional ℝ E] in
theorem actualSkewPositiveSquare_commutes (A R:E→ₗ[ℝ]E) (h:∀x:E,A (R x)=R (A x)) (x:E) :
    actualSkewPositiveSquare A (R x)=R (actualSkewPositiveSquare A x) := by
  change -(A (A (R x)))=R (-(A (A x)))
  rw [h x,h (A x),map_neg]

#print axioms actualMetricSkewOperator_eval
#print axioms actualMetricSkewOperator_injective
#print axioms actualMetricSkewOperator_commutes
#print axioms actualSkewPositiveSquare_properties
end CannasHarness.Chapter28ActualSymplecticMetricSkew
