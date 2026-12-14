import CannasHarness.Chapter26ActualSpRealCoordinateCompact

/-! Literal quaternion carrier and coordinate topology, checked separately.
There is no hypothesis about a quaternion norm or a smooth group atlas. -/

namespace CannasRaw.Ch26ActualSpRealCoordinates

open Matrix Set Topology
open scoped Matrix Quaternion
open CannasHarness.Smooth.Ch26CompactSymplectic
set_option backward.isDefEq.respectTransparency false
noncomputable section

attribute [local instance] quaternionRealCoordTopology quaternionRealCoordT2Space
  quaternion_realCoordTopologicalRing quaternion_realCoordContinuousStar

variable (n : Type*) [Fintype n] [DecidableEq n]
local notation "H" => ℍ[ℝ]
local notation "Mat" => Matrix n n H
local notation "G" => unitary Mat

theorem raw_actual_quaternion_coordinate_topology :
    quaternionRealCoordTopology =
      TopologicalSpace.induced (QuaternionAlgebra.equivProd (-1:ℝ) (0:ℝ) (-1:ℝ))
        (inferInstance : TopologicalSpace (ℝ × ℝ × ℝ × ℝ)) := rfl

theorem raw_actual_Sp_inherited_coordinates_compact_and_equiv :
    CompactSpace G ∧
      ∃ e : G ≃ₜ actualSpRealCoordinateImage (n:=n),
        ∀ Q : G, ∀ i j : n, (e Q).val i j =
          ((Q.val i j).re, (Q.val i j).imI, (Q.val i j).imJ, (Q.val i j).imK) := by
  exact ⟨actualSpGroup_realCoord_compact, actualSpGroupRealCoordinateHomeo, fun _ _ _ => rfl⟩

theorem raw_actual_Sp_both_quaternion_equations_image_closed_compact :
    IsClosed (spMatrixRealCoordHomeo '' {A : Mat | Aᴴ*A = 1 ∧ A*Aᴴ = 1}) ∧
    IsCompact (spMatrixRealCoordHomeo '' {A : Mat | Aᴴ*A = 1 ∧ A*Aᴴ = 1}) := by
  have h : {A : Mat | Aᴴ*A = 1 ∧ A*Aᴴ = 1} = (G : Set Mat) :=
    Set.ext fun A => (actualSp_realCoord_group_mem_iff A).symm
  rw [h]
  exact ⟨actualSpRealCoordinateImage_closed, actualSpRealCoordinateImage_compact⟩

theorem raw_actual_Sp_column_normSq (A : Mat) (h : Aᴴ*A = 1) (h' : A*Aᴴ = 1) (j : n) :
    ∑ i : n, Quaternion.normSq (A i j) = 1 :=
  actualSp_realCoord_column_normSq ⟨A,(actualSp_realCoord_group_mem_iff A).mpr ⟨h,h'⟩⟩ j

#print axioms raw_actual_Sp_inherited_coordinates_compact_and_equiv
#print axioms raw_actual_Sp_both_quaternion_equations_image_closed_compact
#print axioms raw_actual_Sp_column_normSq

end
end CannasRaw.Ch26ActualSpRealCoordinates
