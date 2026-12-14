import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic

/-! The original complex determinant-one unitary matrix group is compact
in its inherited matrix topology. This is a statement on Mathlib's actual
subtype, not on its previously verified traceless skew-Hermitian model. -/

namespace CannasHarness.Smooth.Ch26SpecialUnitary

open Matrix Set
open scoped Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "G" => Matrix.specialUnitaryGroup n ℂ

theorem actualSU_group_mem_iff (A : Mat) :
    A ∈ G ↔ Aᴴ * A = 1 ∧ A.det = 1 := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff',
    Matrix.star_eq_conjTranspose]

theorem actualSU_group_carrier_isClosed : IsClosed (G : Set Mat) := by
  have hmul : Continuous (fun A : Mat => Aᴴ * A) :=
    continuous_id.matrix_conjTranspose.mul continuous_id
  have hdet : Continuous (fun A : Mat => A.det) := continuous_id.matrix_det
  have he : {A : Mat | Aᴴ * A = 1} ∩ {A : Mat | A.det = 1} = (G : Set Mat) :=
    Set.ext fun A => (actualSU_group_mem_iff A).symm
  rw [← he]
  exact (isClosed_eq hmul continuous_const).inter (isClosed_eq hdet continuous_const)

theorem actualSU_group_column_norm_sq (Q : G) (j : n) :
    ∑ i : n, ‖Q.val i j‖^2 = 1 := by
  have h := (actualSU_group_mem_iff Q.val).mp Q.property
  have hj := congrArg (fun A : Mat => A j j) h.1
  have hs : (∑ i : n, ((‖Q.val i j‖^2 : ℝ) : ℂ)) = 1 := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.star_def, Complex.conj_mul', Complex.ofReal_pow] using hj
  have hr := congrArg Complex.reCLM hs
  simpa only [map_sum, Complex.reCLM_apply, Complex.ofReal_re, Complex.one_re] using hr

theorem actualSU_group_entry_norm_le (Q : G) (i j : n) :
    ‖Q.val i j‖ ≤ 1 := by
  have hsq : ‖Q.val i j‖^2 ≤ ∑ k : n, ‖Q.val k j‖^2 :=
    Finset.single_le_sum (f := fun k : n => ‖Q.val k j‖^2)
      (fun k _ => sq_nonneg ‖Q.val k j‖) (Finset.mem_univ i)
  rw [actualSU_group_column_norm_sq Q j] at hsq
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp hsq

theorem actualSU_group_carrier_isCompact : IsCompact (G : Set Mat) := by
  have hBox : IsCompact ((Metric.closedBall (0:ℂ) 1).matrix : Set Mat) :=
    (isCompact_closedBall (0:ℂ) 1).matrix
  refine hBox.of_isClosed_subset actualSU_group_carrier_isClosed ?_
  intro A hA
  refine Set.mem_matrix.mpr fun i j => ?_
  simpa only [Metric.mem_closedBall, dist_zero_right] using actualSU_group_entry_norm_le ⟨A,hA⟩ i j

theorem actualSU_group_compactSpace : CompactSpace G :=
  isCompact_iff_compactSpace.mp actualSU_group_carrier_isCompact

#print axioms actualSU_group_carrier_isClosed
#print axioms actualSU_group_column_norm_sq
#print axioms actualSU_group_entry_norm_le
#print axioms actualSU_group_carrier_isCompact
#print axioms actualSU_group_compactSpace

end CannasHarness.Smooth.Ch26SpecialUnitary
