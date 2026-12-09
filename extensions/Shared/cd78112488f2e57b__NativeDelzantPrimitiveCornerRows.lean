import NativeDelzantIntegralBasisReal
import Mathlib.Tactic.Linarith

/-! Cannas da Silva Theorem 28.2 existence: primitive lattice normals
constructed from actual edge bases, before any facet is enumerated. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace NativeDelzantVertexCone

variable {n : ℕ}

theorem integralDualRow_edge_value (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (i : Fin n) :
    (∑ j, integralDualRow b i j * b i j) = 1 := by
  have he : (realBasis b).repr (realBasis b i) i = 1 := by simp
  rw [realBasis_repr_eq_dualRow,realBasis_apply] at he
  change (∑ j, (integralDualRow b i j : ℝ) * (b i j : ℝ)) = 1 at he
  exact_mod_cast he

/-- The constructed dual row is primitive, from its exact value 1 on the
corresponding integer edge of the actual basis. -/
theorem integralDualRow_primitive (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (i : Fin n) :
    ∀ k : ℤ, (∃ w : Fin n → ℤ, integralDualRow b i = k • w) → k = 1 ∨ k = -1 := by
  rintro k ⟨w,h⟩
  apply Int.eq_one_or_neg_one_of_mul_eq_one (v := ∑ j, w j * b i j)
  calc
    k * (∑ j, w j * b i j) = ∑ j, (k • w) j * b i j := by
      simp [Finset.mul_sum,Pi.smul_apply,mul_assoc]
    _ = ∑ j, integralDualRow b i j * b i j := by rw [← h]
    _ = 1 := integralDualRow_edge_value b i

theorem negative_integralDualRow_primitive (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (i : Fin n) :
    ∀ k : ℤ, (∃ w : Fin n → ℤ, -integralDualRow b i = k • w) → k = 1 ∨ k = -1 := by
  rintro k ⟨w,h⟩
  exact integralDualRow_primitive b i k ⟨-w,by rw [smul_neg,← h,neg_neg]⟩

/-- The outward primitive row is exactly the book's halfspace inequality,
with equality at the chosen vertex. -/
theorem corner_halfspace_eq_negative_dual (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (p x : Fin n → ℝ) (i : Fin n) :
    0 ≤ (realBasis b).repr (x-p) i ↔
      (∑ j, x j * ((-integralDualRow b i) j : ℝ)) ≤
      (∑ j, p j * ((-integralDualRow b i) j : ℝ)) := by
  rw [realBasis_repr_eq_dualRow]
  simp only [Pi.neg_apply,Int.cast_neg,mul_neg,Finset.sum_neg_distrib,
    Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  have hx : (∑ j, x j * (integralDualRow b i j : ℝ)) =
      ∑ j, (integralDualRow b i j : ℝ) * x j :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hp : (∑ j, p j * (integralDualRow b i j : ℝ)) =
      ∑ j, (integralDualRow b i j : ℝ) * p j :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hx,hp]
  constructor
  · intro h
    linarith only [h]
  · intro h
    linarith only [h]

end NativeDelzantVertexCone
