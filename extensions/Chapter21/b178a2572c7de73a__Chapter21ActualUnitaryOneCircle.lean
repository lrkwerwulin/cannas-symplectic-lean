import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix

/-! Cannas da Silva §21.2, PDF p136 b003: the actual (1\times 1) unitary
matrix group is the unit complex circle, with the original matrix action
on one complex coordinate. The ambient change of coordinates is an actual
real linear isometry, not a second matrix group with a prescribed carrier. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section

open scoped Matrix.Norms.Elementwise ComplexConjugate
namespace CannasHarness.Chapter21ActualUnitaryOneCircle

abbrev Mat := Matrix (Fin 1) (Fin 1) ℂ
abbrev U1 := ↥(Matrix.unitaryGroup (Fin 1) ℂ)
abbrev UnitComplex := ↥(unitary ℂ)
abbrev RoundCircle := Metric.sphere (0 : ℂ) 1

def matrixOf (z : ℂ) : Mat := Matrix.of (fun _ _ => z)
def entry (A : Mat) : ℂ := A 0 0

theorem matrixOf_entry (A : Mat) : matrixOf (entry A) = A := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i
  subst j
  rfl

theorem entry_mul (A B : Mat) : entry (A * B) = entry A * entry B := by
  simp [entry, Matrix.mul_apply]

theorem entry_star (A : Mat) : entry (star A) = star (entry A) := by
  exact Matrix.star_apply A 0 0

theorem entry_norm (A : Mat) : ‖entry A‖ = ‖A‖ := by
  refine le_antisymm (Matrix.norm_entry_le_entrywise_sup_norm A) ?_
  refine (Matrix.norm_le_iff (norm_nonneg (entry A))).mpr ?_
  intro i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  rfl

/-- Literal singleton matrix evaluation, including the ambient metric. -/
def actualAmbientEntry : Mat ≃ₗᵢ[ℝ] ℂ where
  toFun := entry
  invFun := matrixOf
  left_inv := matrixOf_entry
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' := entry_norm

theorem complex_mem_unitary_iff (z : ℂ) : z ∈ unitary ℂ ↔ ‖z‖ = 1 := by
  constructor
  · intro hz
    have h : z * star z = 1 := hz.2
    have hn := congrArg norm h
    rw [norm_mul, norm_star, norm_one] at hn
    nlinarith [norm_nonneg z]
  · intro hz
    have h : z * star z = 1 := by
      change z * conj z = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
    exact ⟨by rwa [mul_comm], h⟩

theorem matrix_mem_unitary_iff (A : Mat) :
    A ∈ Matrix.unitaryGroup (Fin 1) ℂ ↔ entry A ∈ unitary ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Unitary.mem_iff]
  have h1 : entry (1 : Mat) = 1 := by simp [entry]
  constructor
  · intro h
    have he := congrArg entry h
    rw [entry_mul, entry_star, h1] at he
    exact ⟨by rwa [mul_comm], he⟩
  · intro h
    apply actualAmbientEntry.injective
    change entry (A * star A) = entry (1 : Mat)
    rw [entry_mul, entry_star, h1]
    exact h.2

/-- Exact multiplicative equivalence: the matrix product is not replaced. -/
def actualUnitaryOneMulEquiv : U1 ≃* UnitComplex where
  toFun A := ⟨entry A.val, (matrix_mem_unitary_iff A.val).mp A.property⟩
  invFun z := ⟨matrixOf z.val, (matrix_mem_unitary_iff _).mpr z.property⟩
  left_inv A := Subtype.ext (matrixOf_entry A.val)
  right_inv _ := Subtype.ext rfl
  map_mul' A B := Subtype.ext (entry_mul A.val B.val)

theorem unitaryOne_toCircle (A : U1) : entry A.val ∈ RoundCircle :=
  mem_sphere_zero_iff_norm.mpr
    ((complex_mem_unitary_iff _).mp (actualUnitaryOneMulEquiv A).property)

/-- Homeomorphism for the original matrix subtype and metric circle topologies. -/
def actualUnitaryOneCircle : U1 ≃ₜ RoundCircle where
  toFun A := ⟨entry A.val, unitaryOne_toCircle A⟩
  invFun z := actualUnitaryOneMulEquiv.symm
    ⟨z.val, (complex_mem_unitary_iff _).mpr (mem_sphere_zero_iff_norm.mp z.property)⟩
  left_inv A := Subtype.ext (matrixOf_entry A.val)
  right_inv _ := Subtype.ext rfl
  continuous_toFun := (actualAmbientEntry.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (actualAmbientEntry.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem actualUnitaryOneCircle_mul (A B : U1) :
    (actualUnitaryOneCircle (A * B)).val =
      (actualUnitaryOneCircle A).val * (actualUnitaryOneCircle B).val :=
  entry_mul A.val B.val

theorem actualUnitaryOneCircle_det (A : U1) :
    (actualUnitaryOneCircle A).val = Matrix.det A.val :=
  (Matrix.det_fin_one A.val).symm

/-- The defining matrix action becomes complex multiplication on the actual single coordinate. -/
theorem actualUnitaryOne_mulVec (A : U1) (v : Fin 1 → ℂ) :
    (Matrix.mulVec A.val v) 0 = (actualUnitaryOneCircle A).val * v 0 := by
  simp [Matrix.mulVec, dotProduct, actualUnitaryOneCircle, entry]

#print axioms actualAmbientEntry
#print axioms matrix_mem_unitary_iff
#print axioms actualUnitaryOneMulEquiv
#print axioms actualUnitaryOneCircle
#print axioms actualUnitaryOneCircle_mul
#print axioms actualUnitaryOneCircle_det
#print axioms actualUnitaryOne_mulVec
end CannasHarness.Chapter21ActualUnitaryOneCircle
