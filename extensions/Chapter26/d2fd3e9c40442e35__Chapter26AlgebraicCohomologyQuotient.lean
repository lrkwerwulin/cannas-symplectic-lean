import CannasHarness.Chapter26AlgebraicCESquare
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases

/-! The true real-coefficient cohomology quotients of the checked original
differential, and its printed degree-one and degree-two evaluation formulas. -/

open Finset Function
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace CannasHarness.Chapter26AlgebraicCE

/- A thin explicit interface to the stock quotient of a submodule, keeping
elaboration of the structural instances separate from the differential. -/
namespace QuotientSupport

variable {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

abbrev Of (P : Submodule R V) (B : Submodule R ↥P) : Type _ :=
  @HasQuotient.Quotient ↥P (Submodule R ↥P) Submodule.hasQuotient B

def project (P : Submodule R V) (B : Submodule R ↥P) : ↥P →ₗ[R] Of P B :=
  @Submodule.mkQ R ↥P _ _ _ B

theorem project_eq_zero (P : Submodule R V) (B : Submodule R ↥P) (z : P) :
    project P B z = 0 ↔ z ∈ B := Submodule.Quotient.mk_eq_zero B

def ofBot (P : Submodule R V) (B : Submodule R ↥P) (e : B = ⊥) : Of P B ≃ₗ[R] ↥P :=
  @Submodule.quotEquivOfEqBot R ↥P _ _ _ B e

theorem ofBot_project (P : Submodule R V) (B : Submodule R ↥P) (e : B = ⊥) (x : P) :
    ofBot P B e (project P B x) = x := Submodule.quotEquivOfEqBot_apply_mk B e x

def mapEquiv (P : Submodule R V) (Q : Submodule R W)
    (B : Submodule R ↥P) (C : Submodule R ↥Q)
    (e : ↥P ≃ₗ[R] ↥Q) (h : B.map e.toLinearMap = C) : Of P B ≃ₗ[R] Of Q C :=
  Submodule.Quotient.equiv B C e h

theorem mapEquiv_project (P : Submodule R V) (Q : Submodule R W)
    (B : Submodule R ↥P) (C : Submodule R ↥Q)
    (e : ↥P ≃ₗ[R] ↥Q) (h : B.map e.toLinearMap = C) (z : P) :
    mapEquiv P Q B C e h (project P B z) = project Q C (e z) := rfl

end QuotientSupport

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

abbrev Cycles (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (k : ℕ) :=
  LinearMap.ker (delta k : Cochain 𝔤 k →ₗ[ℝ] Cochain 𝔤 (k + 1))

/-- The true coboundary into the submodule of cocycles of the exact checked differential. -/
noncomputable def deltaToCycles (k : ℕ) : Cochain 𝔤 k →ₗ[ℝ] Cycles 𝔤 (k + 1) :=
  (delta k).codRestrict _ (fun c => original_delta_square k c)

noncomputable def Boundaries (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] :
    (k : ℕ) → Submodule ℝ (Cycles 𝔤 k)
  | 0 => ⊥
  | k + 1 => LinearMap.range (deltaToCycles k)

abbrev Cohomology (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (k : ℕ) : Type _ :=
  QuotientSupport.Of (Cycles 𝔤 k) (Boundaries 𝔤 k)

/-- Actual map from cocycles to cohomology classes in every degree. -/
noncomputable def classOf (k : ℕ) : Cycles 𝔤 k →ₗ[ℝ] Cohomology 𝔤 k :=
  QuotientSupport.project (Cycles 𝔤 k) (Boundaries 𝔤 k)

theorem classOf_succ_eq_zero (k : ℕ) (z : Cycles 𝔤 (k + 1)) :
    classOf (k + 1) z = 0 ↔ ∃ b : Cochain 𝔤 k, delta k b = z.1 := by
  rw [classOf, QuotientSupport.project_eq_zero]
  change (∃ b, deltaToCycles k b = z) ↔ _
  exact exists_congr (fun b => Subtype.ext_iff)

theorem boundaries_one_eq_bot : Boundaries 𝔤 1 = ⊥ := by
  apply eq_bot_iff.mpr
  rintro z ⟨c, rfl⟩
  rw [Submodule.mem_bot]
  exact Subtype.ext (delta_zero c)

/-- Tuples used for the exact original low-degree expressions. -/
def oneArg {A : Type*} (x : A) : Fin 1 → A := fun _ => x
def twoArgs {A : Type*} (x y : A) : Fin 2 → A := Fin.cons x (oneArg y)
def threeArgs {A : Type*} (x y z : A) : Fin 3 → A := Fin.cons x (twoArgs y z)

theorem oneArg_surjective {A : Type*} (v : Fin 1 → A) : oneArg (v 0) = v := by
  funext i
  exact congrArg v (Subsingleton.elim _ _)

theorem twoArgs_surjective {A : Type*} (v : Fin 2 → A) : twoArgs (v 0) (v 1) = v := by
  funext i; fin_cases i <;> rfl

theorem threeArgs_surjective {A : Type*} (v : Fin 3 → A) :
    threeArgs (v 0) (v 1) (v 2) = v := by
  funext i; fin_cases i <;> rfl

theorem twoArgs_skew (c : Cochain 𝔤 2) (x y : 𝔤) :
    c (twoArgs x y) = -c (twoArgs y x) := by
  rw [← c.map_swap (twoArgs y x) Fin.zero_ne_one]
  congr 1
  funext i
  fin_cases i <;> simp [twoArgs, oneArg]

private theorem update_oneArg {A : Type*} (x y : A) : update (oneArg x) 0 y = oneArg y := by
  funext i; fin_cases i
  exact update_self _ _ _

private theorem update_twoArgs_zero {A : Type*} (x y v : A) :
    update (twoArgs x y) 0 v = twoArgs v y := by
  exact @Fin.update_cons_zero 1 (fun _ => A) x (oneArg y) v

private theorem update_twoArgs_one {A : Type*} (x y v : A) :
    update (twoArgs x y) 1 v = twoArgs x v := by
  change update (Fin.cons x (oneArg y) : Fin 2 → A) (0 : Fin 1).succ v = twoArgs x v
  rw [← Fin.cons_update, update_oneArg]
  rfl

/-- The author's original first-degree differential really is the negative bracket evaluation. -/
theorem delta_one_printed (b : Cochain 𝔤 1) (x y : 𝔤) :
    delta 1 b (twoArgs x y) = -b (oneArg ⁅x, y⁆) := by
  rw [twoArgs, delta_cons 0 b x (oneArg y), delta_zero, AlternatingMap.zero_apply, sub_zero,
    Fin.sum_univ_one, update_oneArg]
  rfl

/-- The author's original second-degree signs and argument order. -/
theorem delta_two_printed (c : Cochain 𝔤 2) (x y z : 𝔤) :
    delta 2 c (threeArgs x y z) =
      -c (twoArgs ⁅x, y⁆ z) + c (twoArgs ⁅x, z⁆ y) - c (twoArgs ⁅y, z⁆ x) := by
  rw [threeArgs, delta_cons 1 c x (twoArgs y z), Fin.sum_univ_two, delta_one_printed,
    update_twoArgs_zero, update_twoArgs_one]
  change -(c (twoArgs ⁅x,y⁆ z) + c (twoArgs y ⁅x,z⁆)) - -c (twoArgs x ⁅y,z⁆) = _
  rw [twoArgs_skew c y ⁅x,z⁆, twoArgs_skew c x ⁅y,z⁆]
  abel

end CannasHarness.Chapter26AlgebraicCE

#print axioms CannasHarness.Chapter26AlgebraicCE.classOf_succ_eq_zero
#print axioms CannasHarness.Chapter26AlgebraicCE.delta_one_printed
#print axioms CannasHarness.Chapter26AlgebraicCE.delta_two_printed
