import CannasHarness.Chapter22ActualHW17LiePoissonTrivector
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A separate nonabelian two-dimensional affine Lie algebra example. The
printed sign yields a nonzero bracket, and Leibniz is tested on a square. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff
open CannasHarness.Smooth.Ch22HW17
open scoped CannasHarness.Smooth.Ch22HW17

namespace CannasHW17RAW

local notation "A" => (ℝ × ℝ)

def affBracket (x y : A) : A := (0,x.1*y.2-y.1*x.2)

local instance : LieRing A where
  toAddCommGroup := inferInstance
  bracket := affBracket
  add_lie x y z := by
    change affBracket (x+y) z = affBracket x z + affBracket y z
    ext <;> simp [affBracket]
    ring
  lie_add x y z := by
    change affBracket x (y+z) = affBracket x y + affBracket x z
    ext <;> simp [affBracket]
    ring
  lie_self x := by
    change affBracket x x = 0
    ext <;> simp [affBracket]
  leibniz_lie x y z := by
    change affBracket x (affBracket y z) =
      affBracket (affBracket x y) z + affBracket y (affBracket x z)
    ext <;> simp [affBracket]
    ring

local instance : LieAlgebra ℝ A where
  toModule := inferInstance
  lie_smul r x y := by
    change affBracket x (r • y) = r • affBracket x y
    ext <;> simp [affBracket,smul_eq_mul]
    ring

-- The generic construction uses the basis-induced norm, not the unrelated
-- default norm dictionary for this concrete product type.
local instance : NormedAddCommGroup A := hw17LieNormedAddCommGroup A

local instance : SeminormedAddCommGroup A :=
  (hw17LieNormedAddCommGroup A).toSeminormedAddCommGroup

local instance : NormedSpace ℝ A := hw17LieNormedSpace A

local notation "D" => Hw17LieDual A

local instance : NormedAddCommGroup D :=
  ContinuousLinearMap.toNormedAddCommGroup (E := A) (F := ℝ) (σ₁₂ := RingHom.id ℝ)

local instance : SeminormedAddCommGroup D :=
  ContinuousLinearMap.toSeminormedAddCommGroup (E := A) (F := ℝ) (σ₁₂ := RingHom.id ℝ)

local instance : NormedSpace ℝ D :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (E := A) (F := ℝ) (σ₁₂ := RingHom.id ℝ)

def ξ0 : D := hw17AlgebraicToContinuousDual A (LinearMap.snd ℝ ℝ ℝ)

def p : D → ℝ := hw17LinearEvaluationFunction A (1,0)
def q : D → ℝ := hw17LinearEvaluationFunction A (0,1)

theorem rawPositiveCanonicalSign : hw17LiePoissonBracket A p q ξ0 = 1 := by
  unfold p q
  rw [hw17LiePoissonBracket_linear_functions]
  change (1:ℝ)*1-0*0 = 1
  norm_num

theorem rawNegativeReversedSign : hw17LiePoissonBracket A q p ξ0 = -1 := by
  rw [hw17LiePoissonBracket_skew A q p ξ0,rawPositiveCanonicalSign]

theorem rawSquareBracket : hw17LiePoissonBracket A p (q*q) ξ0 = 2 := by
  have hq := hw17LinearEvaluationFunction_smooth A (0,1)
  rw [homework17_6_actual_liePoisson_leibniz_at A p q q ξ0
    (hq.differentiable (by simp) ξ0) (hq.differentiable (by simp) ξ0),rawPositiveCanonicalSign]
  change (1:ℝ) * 1 + 1 * 1 = 2
  norm_num

theorem rawNonlinearJacobi : hw17LiePoissonJacobiator A (p*p) (q*q) (p+q) = 0 := by
  have hp := hw17LinearEvaluationFunction_smooth A (1,0)
  have hq := hw17LinearEvaluationFunction_smooth A (0,1)
  exact homework17_8_actual_liePoisson_jacobi A (hp.mul hp) (hq.mul hq) (hp.add hq)

#print axioms rawPositiveCanonicalSign
#print axioms rawNegativeReversedSign
#print axioms rawSquareBracket
#print axioms rawNonlinearJacobi
end CannasHW17RAW
