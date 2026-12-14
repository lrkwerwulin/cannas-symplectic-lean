import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic

/-! Compactness of the actual full unitary group, not merely its
determinant-one subgroup. Topology is the inherited matrix topology. -/

namespace CannasHarness.Smooth.Ch26FullUnitary

open Matrix Set
open scoped Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "G" => Matrix.unitaryGroup n ℂ

theorem actualU_group_carrier_isClosed : IsClosed (G : Set Mat) := by
  have hmul : Continuous (fun A : Mat => Aᴴ * A) := continuous_id.matrix_conjTranspose.mul continuous_id
  have he : {A : Mat | Aᴴ * A = 1} = (G : Set Mat) :=
    Set.ext fun A => Matrix.mem_unitaryGroup_iff'.symm
  rw [← he]
  exact isClosed_eq hmul continuous_const

theorem actualU_group_column_norm_sq (Q : G) (j : n) :
    ∑ i : n, ‖Q.val i j‖^2 = 1 := by
  have h := Matrix.mem_unitaryGroup_iff'.mp Q.property
  rw [Matrix.star_eq_conjTranspose] at h
  have hj := congrArg (fun A : Mat => A j j) h
  have hs : (∑ i : n, ((‖Q.val i j‖^2 : ℝ) : ℂ)) = 1 := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.star_def, Complex.conj_mul', Complex.ofReal_pow] using hj
  have hr := congrArg Complex.reCLM hs
  simpa only [map_sum, Complex.reCLM_apply, Complex.ofReal_re, Complex.one_re] using hr

theorem actualU_group_entry_norm_le (Q : G) (i j : n) : ‖Q.val i j‖ ≤ 1 := by
  have hsq : ‖Q.val i j‖^2 ≤ ∑ k : n, ‖Q.val k j‖^2 :=
    Finset.single_le_sum (f := fun k : n => ‖Q.val k j‖^2)
      (fun k _ => sq_nonneg ‖Q.val k j‖) (Finset.mem_univ i)
  rw [actualU_group_column_norm_sq Q j] at hsq
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp hsq

theorem actualU_group_carrier_isCompact : IsCompact (G : Set Mat) := by
  have hBox : IsCompact ((Metric.closedBall (0:ℂ) 1).matrix : Set Mat) :=
    (isCompact_closedBall (0:ℂ) 1).matrix
  refine hBox.of_isClosed_subset actualU_group_carrier_isClosed ?_
  intro A hA
  refine Set.mem_matrix.mpr fun i j => ?_
  simpa only [Metric.mem_closedBall, dist_zero_right] using actualU_group_entry_norm_le ⟨A,hA⟩ i j

theorem actualU_group_compactSpace : CompactSpace G :=
  isCompact_iff_compactSpace.mp actualU_group_carrier_isCompact

#print axioms actualU_group_carrier_isClosed
#print axioms actualU_group_column_norm_sq
#print axioms actualU_group_compactSpace

end CannasHarness.Smooth.Ch26FullUnitary
