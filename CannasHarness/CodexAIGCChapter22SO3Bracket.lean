import CannasHarness.CodexAIGCChapter22SO3Adjoint
import Mathlib.Algebra.Lie.Basic

/-! Cannas da Silva §22.4 physical PDF145:b002:
the exact matrix commutator on the real skew-axis model is the cross product.
The resulting native Mathlib Lie algebra structures are algebraic; no
identification with the tangent of a constructed SO(3) manifold is asserted. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Matrix

namespace CannasHarness.Smooth.Ch22AngularMomentum
open Ch18Gradient Matrix
local notation "V" => Coordinates 3
local notation "A" => Matrix (Fin 3) (Fin 3) ℝ

/-- The exact commutator and orientation asserted in the source. -/
theorem axis_commutator (a b : V) :
    axisMatrix a * axisMatrix b - axisMatrix b * axisMatrix a = axisMatrix (cross a b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axisMatrix, cross] <;> ring

/-- Mathlib Lie ring on the actual Euclidean axis vectors with cross bracket. -/
@[reducible] def axisVectorLieRing : LieRing V where
  bracket := cross
  add_lie x y z := by
    ext i
    fin_cases i <;> simp [cross] <;> ring
  lie_add x y z := by
    ext i
    fin_cases i <;> simp [cross] <;> ring
  lie_self x := by
    ext i
    fin_cases i <;> simp [cross] <;> ring
  leibniz_lie x y z := by
    ext i
    fin_cases i <;> simp [cross] <;> ring

attribute [local instance] axisVectorLieRing

/-- The cross bracket is a native real Lie algebra bracket. -/
@[reducible] def axisVectorLieAlgebra : LieAlgebra ℝ V where
  toModule := inferInstance
  lie_smul t x y := by
    change cross x (t • y) = t • cross x y
    ext i
    fin_cases i <;> simp [cross, smul_eq_mul] <;> ring

attribute [local instance] axisVectorLieAlgebra

private theorem axisEquiv_bracket (a b : V) :
    (axisEquiv (cross a b)).val =
      (axisEquiv a).val * (axisEquiv b).val - (axisEquiv b).val * (axisEquiv a).val :=
  (axis_commutator a b).symm

/-- Matrix commutator closes on the actual skew submodule; the definition
picks the representative via the verified axis equivalence. -/
def skewBracket (B C : skew3) : skew3 :=
  axisEquiv (cross (axisEquiv.symm B) (axisEquiv.symm C))

theorem skewBracket_val (B C : skew3) : (skewBracket B C).val =
    B.val * C.val - C.val * B.val := by
  unfold skewBracket
  rw [axisEquiv_bracket, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Algebraic Lie ring on the actual space of skew matrices, not an
unrelated type. Its bracket agrees with ordinary matrix subtraction of products. -/
@[reducible] def skewLieRing : LieRing skew3 where
  bracket := skewBracket
  add_lie x y z := by
    apply Subtype.ext
    change (skewBracket (x+y) z).val = (skewBracket x z).val + (skewBracket y z).val
    simp only [skewBracket_val, Submodule.coe_add, add_mul, mul_add]
    abel
  lie_add x y z := by
    apply Subtype.ext
    change (skewBracket x (y+z)).val = (skewBracket x y).val + (skewBracket x z).val
    simp only [skewBracket_val, Submodule.coe_add, add_mul, mul_add]
    abel
  lie_self x := Subtype.ext (by change (skewBracket x x).val = 0; rw [skewBracket_val, sub_self])
  leibniz_lie x y z := by
    apply Subtype.ext
    change (skewBracket x (skewBracket y z)).val =
      (skewBracket (skewBracket x y) z).val + (skewBracket y (skewBracket x z)).val
    simp only [skewBracket_val, mul_sub, sub_mul, mul_assoc]
    abel

attribute [local instance] skewLieRing

@[reducible] def skewLieAlgebra : LieAlgebra ℝ skew3 where
  toModule := inferInstance
  lie_smul t x y := by
    apply Subtype.ext
    change (skewBracket x (t • y)).val = t • (skewBracket x y).val
    rw [skewBracket_val, skewBracket_val, Submodule.coe_smul, mul_smul_comm, smul_mul_assoc, smul_sub]

attribute [local instance] skewLieAlgebra

/-- The ordinary axis identification, now a literal native Mathlib Lie equivalence. -/
def axisLieEquiv : V ≃ₗ⁅ℝ⁆ skew3 where
  toFun := axisEquiv
  invFun := axisEquiv.symm
  left_inv := axisEquiv.symm_apply_apply
  right_inv := axisEquiv.apply_symm_apply
  map_add' := axisEquiv.map_add
  map_smul' := axisEquiv.map_smul
  map_lie' := by
    intro x y
    change axisEquiv (cross x y) = skewBracket (axisEquiv x) (axisEquiv y)
    rw [skewBracket, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

#print axioms axis_commutator
#print axioms skewBracket_val
#print axioms axisLieEquiv
end CannasHarness.Smooth.Ch22AngularMomentum
