import Mathlib.Algebra.Lie.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Pi

/-! The actual product of a family of real Lie algebras has its usual
pointwise real operations and Lie bracket, with coordinate maps. -/

namespace CannasHarness.Smooth.Ch26LieProduct

variable {ι : Type*} (L : ι → Type*) [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℝ (L i)]

scoped instance productLieRing : LieRing (∀ i, L i) where
  bracket x y i := ⁅x i, y i⁆
  add_lie x y z := funext fun i => add_lie (x i) (y i) (z i)
  lie_add x y z := funext fun i => lie_add (x i) (y i) (z i)
  lie_self x := funext fun i => lie_self (x i)
  leibniz_lie x y z := funext fun i => leibniz_lie (x i) (y i) (z i)

scoped instance productLieAlgebra : LieAlgebra ℝ (∀ i, L i) where
  lie_smul r x y := funext fun i => lie_smul r (x i) (y i)

omit [∀ i, LieAlgebra ℝ (L i)] in
@[simp] theorem bracket_apply (x y : ∀ i, L i) (i : ι) :
    (⁅x,y⁆ : ∀ i, L i) i = ⁅x i,y i⁆ := rfl

/-- Exact evaluation is a real Lie algebra homomorphism. -/
def project (i : ι) : (∀ j, L j) →ₗ⁅ℝ⁆ L i where
  toLinearMap := LinearMap.proj i
  map_lie' := by intros; rfl

@[simp] theorem project_apply (i : ι) (x : ∀ j, L j) : project L i x = x i := rfl

theorem project_surjective (i : ι) : Function.Surjective (project L i) :=
  LinearMap.proj_surjective i

variable [DecidableEq ι]

/-- Insert one coordinate, all other components being the actual zeros. -/
def insert (i : ι) : L i →ₗ⁅ℝ⁆ (∀ j, L j) where
  toLinearMap := LinearMap.single ℝ L i
  map_lie' := by
    intro x y
    funext j
    change Pi.single i ⁅x,y⁆ j = ⁅Pi.single i x j,Pi.single i y j⁆
    by_cases h : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne h]

@[simp] theorem insert_apply (i : ι) (x : L i) :
    insert L i x = Pi.single i x := rfl

/-- The exact coordinate injection is stable under any ambient bracket. -/
theorem bracket_insert (p : ∀ i, L i) (i : ι) (x : L i) :
    ⁅p,insert L i x⁆ = insert L i ⁅p i,x⁆ := by
  funext j
  simp only [bracket_apply,insert_apply]
  by_cases h : j = i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne h]

theorem sum_insert [Fintype ι] (p : ∀ i, L i) :
    ∑ i, insert L i (p i) = p := LinearMap.sum_single_apply L p

#print axioms project_surjective
#print axioms bracket_insert
#print axioms sum_insert
end CannasHarness.Smooth.Ch26LieProduct
