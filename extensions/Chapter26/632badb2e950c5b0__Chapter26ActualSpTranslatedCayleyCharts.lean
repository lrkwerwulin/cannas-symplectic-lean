import CannasHarness.Chapter26ActualSpIdentityCayleySmooth
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Geometry.Manifold.ChartedSpace

/-! Translate the actual Sp(n) Cayley identity chart by genuine original
quaternion matrix left multiplications in its inherited four-real topology. -/

namespace CannasHarness.Smooth.Ch26CompactSymplectic

open Set Function Matrix Topology
open scoped Matrix Quaternion
noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [local instance] quaternionRealCoordTopology quaternionRealCoordT2Space
  quaternion_realCoordTopologicalRing quaternion_realCoordContinuousStar

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℍ[ℝ]
local notation "G" => unitary Mat
local notation "K" => (spRealSkewModel n)
local notation "c" => spRealCoordinateLin n

/-- The topology is exactly the previously checked inherited coordinate
topology of the original literal quaternion matrices. -/
theorem spActualGroup_coordinate_isInducing :
    IsInducing (fun Q : G => c Q.val) := by
  have he : (fun Q : G => c Q.val) =
      (spRealCoordinateHomeo n) ∘ (Subtype.val : G → Mat) :=
    funext fun Q => (spRealCoordinateHomeo_eq_lin Q.val).symm
  rw [he]
  exact (spRealCoordinateHomeo n).isEmbedding.isInducing.comp
    (IsInducing.subtypeVal : IsInducing (Subtype.val : G → Mat))

theorem spActualGroup_inv_val (g : G) : (g⁻¹).val = g.valᴴ := rfl

theorem spActualGroup_continuous_inv : Continuous (Inv.inv : G → G) := by
  apply IsInducing.subtypeVal.continuous_iff.mpr
  change Continuous (fun Q : G => (Q⁻¹).val)
  simp only [spActualGroup_inv_val]
  exact continuous_subtype_val.matrix_conjTranspose

/-- No manifold or smooth-group structure is presupposed. -/
def spActualLeftMulHomeo (g : G) : G ≃ₜ G where
  toFun Q := g * Q
  invFun Q := g⁻¹ * Q
  left_inv Q := by simp
  right_inv Q := by simp
  continuous_toFun := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun Q : G => g.val * Q.val)
    exact continuous_const.mul continuous_subtype_val
  continuous_invFun := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun Q : G => (g⁻¹).val * Q.val)
    exact continuous_const.mul continuous_subtype_val

def spTranslatedCayleyChart (g : G) : OpenPartialHomeomorph G K :=
  (spActualLeftMulHomeo g).symm.toOpenPartialHomeomorph.trans (actualSpIdentityCayleyChart n)

theorem spTranslatedCayleyChart_apply (g Q : G) :
    spTranslatedCayleyChart g Q = actualSpIdentityCayleyChart n (g⁻¹ * Q) := rfl

theorem spTranslatedCayleyChart_symm_apply (g : G) (x : K) :
    (spTranslatedCayleyChart g).symm x = g * (actualSpIdentityCayleyChart n).symm x := rfl

theorem spTranslatedCayleyChart_source (g Q : G) :
    Q ∈ (spTranslatedCayleyChart g).source ↔ IsUnit ((g⁻¹*Q).val+1) := by
  simp [spTranslatedCayleyChart,spActualLeftMulHomeo,actualSpIdentityCayleyChart,spRealCayleyGroupPatch]

theorem spTranslatedCayleyChart_target (g : G) :
    (spTranslatedCayleyChart g).target = (actualSpIdentityCayleyChart n).target := by
  simp [spTranslatedCayleyChart]

theorem spTranslatedCayleyChart_center (g : G) :
    g ∈ (spTranslatedCayleyChart g).source ∧ spTranslatedCayleyChart g g = 0 := by
  rw [spTranslatedCayleyChart_source,spTranslatedCayleyChart_apply,inv_mul_cancel]
  exact actualSpIdentityCayleyChart_at_one (n := n)

theorem spTranslatedCayleyChart_zero_center (g : G) : (spTranslatedCayleyChart g).symm 0 = g := by
  rw [← (spTranslatedCayleyChart_center g).2]
  exact (spTranslatedCayleyChart g).left_inv (spTranslatedCayleyChart_center g).1

/-- ChartAt is the original translated local homeomorphism at every point,
for the original topology of the quaternion matrices. -/
@[implicit_reducible]
def actualSpTranslatedCayleyAtlas (n : Type*) [Fintype n] [DecidableEq n] :
    ChartedSpace (spRealSkewModel n) (unitary (Matrix n n ℍ[ℝ])) where
  atlas := Set.range (spTranslatedCayleyChart (n := n))
  chartAt := spTranslatedCayleyChart
  mem_chart_source := fun g => (spTranslatedCayleyChart_center g).1
  chart_mem_atlas := Set.mem_range_self

#print axioms spActualGroup_coordinate_isInducing
#print axioms spActualGroup_continuous_inv
#print axioms spActualLeftMulHomeo
#print axioms spTranslatedCayleyChart_source
#print axioms spTranslatedCayleyChart_center
#print axioms actualSpTranslatedCayleyAtlas

end
end CannasHarness.Smooth.Ch26CompactSymplectic
