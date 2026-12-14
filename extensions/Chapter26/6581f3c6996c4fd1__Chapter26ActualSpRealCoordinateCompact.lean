import CannasHarness.Chapter26ActualQuaternionRealCoordinateTopology
import Mathlib.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith

/-! The real-coordinate image of the actual Hamilton quaternion unitary
matrix group is closed and bounded, hence compact. We transport this
back to the very same carrier using its inherited coordinate topology,
not a replacement matrix group or an assumed stock norm topology. -/

namespace CannasHarness.Smooth.Ch26CompactSymplectic

open Matrix Set Topology
open scoped Matrix Quaternion
set_option backward.isDefEq.respectTransparency false
noncomputable section

attribute [local instance] quaternionRealCoordTopology quaternionRealCoordT2Space
  quaternion_realCoordTopologicalRing quaternion_realCoordContinuousStar

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "H" => ℍ[ℝ]
local notation "Mat" => Matrix n n H
local notation "RealMat" => Matrix n n QuaternionRealQuad
local notation "G" => unitary Mat

theorem actualSp_realCoord_group_mem_iff (A : Mat) :
    A ∈ G ↔ Aᴴ*A = 1 ∧ A*Aᴴ = 1 := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]

theorem actualSp_realCoord_group_closed : IsClosed (G : Set Mat) := by
  have hleft : Continuous (fun A : Mat => Aᴴ*A) :=
    continuous_id.matrix_conjTranspose.mul continuous_id
  have hright : Continuous (fun A : Mat => A*Aᴴ) :=
    continuous_id.mul continuous_id.matrix_conjTranspose
  have he : {A : Mat | Aᴴ*A = 1} ∩ {A : Mat | A*Aᴴ = 1} = (G : Set Mat) :=
    Set.ext fun A => (actualSp_realCoord_group_mem_iff A).symm
  rw [← he]
  exact (isClosed_eq hleft continuous_const).inter (isClosed_eq hright continuous_const)

theorem actualSp_realCoord_column_normSq (Q : G) (j : n) :
    ∑ i : n, Quaternion.normSq (Q.val i j) = 1 := by
  have h := (actualSp_realCoord_group_mem_iff Q.val).mp Q.property
  have hj := congrArg (fun A : Mat => A j j) h.1
  have hs : (∑ i : n, ((Quaternion.normSq (Q.val i j) : ℝ) : H)) = 1 := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Quaternion.star_mul_self] using hj
  let r : H →ₗ[ℝ] ℝ := QuaternionAlgebra.reₗ (-1 : ℝ) (0 : ℝ) (-1 : ℝ)
  have hr := congrArg r hs
  rw [map_sum] at hr
  change (∑ i : n, ((Quaternion.normSq (Q.val i j) : ℝ) : H).re) = (1:H).re at hr
  simpa only [Quaternion.re_coe, Quaternion.re_one] using hr

theorem actualSp_realCoord_entry_normSq_le (Q : G) (i j : n) :
    Quaternion.normSq (Q.val i j) ≤ 1 := by
  rw [← actualSp_realCoord_column_normSq Q j]
  exact Finset.single_le_sum (f := fun k => Quaternion.normSq (Q.val k j))
    (fun _ _ => Quaternion.normSq_nonneg) (Finset.mem_univ i)

omit [Fintype n] [DecidableEq n] in
def spMatrixRealCoordHomeo : Mat ≃ₜ RealMat := by
  change (n → n → H) ≃ₜ (n → n → QuaternionRealQuad)
  exact Homeomorph.piCongrRight fun _ => Homeomorph.piCongrRight fun _ => quaternionRealCoordHomeo

omit [Fintype n] [DecidableEq n] in
theorem spMatrixRealCoordHomeo_apply (A : Mat) (i j : n) :
    spMatrixRealCoordHomeo A i j = ((A i j).re, (A i j).imI, (A i j).imJ, (A i j).imK) := rfl

def quaternionRealCoordBox : Set QuaternionRealQuad :=
  Set.Icc (-1:ℝ) 1 ×ˢ (Set.Icc (-1:ℝ) 1 ×ˢ (Set.Icc (-1:ℝ) 1 ×ˢ Set.Icc (-1:ℝ) 1))

theorem quaternionRealCoordBox_compact : IsCompact quaternionRealCoordBox :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

theorem quaternionRealCoords_mem_box {q : H} (hq : Quaternion.normSq q ≤ 1) :
    quaternionRealCoordHomeo q ∈ quaternionRealCoordBox := by
  have hsum : q.re^2 + q.imI^2 + q.imJ^2 + q.imK^2 ≤ 1 := by
    simpa only [Quaternion.normSq_def'] using hq
  change q.re ∈ Set.Icc (-1:ℝ) 1 ∧ q.imI ∈ Set.Icc (-1:ℝ) 1 ∧
    q.imJ ∈ Set.Icc (-1:ℝ) 1 ∧ q.imK ∈ Set.Icc (-1:ℝ) 1
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    apply abs_le.mp
    apply (sq_le_one_iff_abs_le_one _).mp
    nlinarith only [hsum, sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]

def actualSpRealCoordinateImage : Set RealMat :=
  spMatrixRealCoordHomeo '' (G : Set Mat)

theorem actualSpRealCoordinateImage_closed : IsClosed (actualSpRealCoordinateImage (n:=n)) :=
  spMatrixRealCoordHomeo.isClosedMap _ actualSp_realCoord_group_closed

theorem actualSpRealCoordinateImage_subset_box :
    actualSpRealCoordinateImage (n:=n) ⊆ (quaternionRealCoordBox.matrix : Set RealMat) := by
  rintro _ ⟨A,hA,rfl⟩
  exact Set.mem_matrix.mpr fun i j =>
    quaternionRealCoords_mem_box (actualSp_realCoord_entry_normSq_le ⟨A,hA⟩ i j)

theorem actualSpRealCoordinateImage_compact : IsCompact (actualSpRealCoordinateImage (n:=n)) :=
  quaternionRealCoordBox_compact.matrix.of_isClosed_subset actualSpRealCoordinateImage_closed
    actualSpRealCoordinateImage_subset_box

/-- Same literal quaternionic group carrier, with its inherited
real-coordinate topology, is homeomorphic to the proved compact image. -/
def actualSpGroupRealCoordinateHomeo : G ≃ₜ actualSpRealCoordinateImage (n:=n) :=
  spMatrixRealCoordHomeo.isEmbedding.homeomorphImage (G : Set Mat)

theorem actualSpGroup_realCoord_compact : CompactSpace G :=
  isCompact_iff_compactSpace.mp
    (spMatrixRealCoordHomeo.isCompact_image.mp actualSpRealCoordinateImage_compact)

#print axioms actualSp_realCoord_group_closed
#print axioms actualSp_realCoord_column_normSq
#print axioms spMatrixRealCoordHomeo_apply
#print axioms quaternionRealCoords_mem_box
#print axioms actualSpRealCoordinateImage_compact
#print axioms actualSpGroupRealCoordinateHomeo
#print axioms actualSpGroup_realCoord_compact

end
end CannasHarness.Smooth.Ch26CompactSymplectic
