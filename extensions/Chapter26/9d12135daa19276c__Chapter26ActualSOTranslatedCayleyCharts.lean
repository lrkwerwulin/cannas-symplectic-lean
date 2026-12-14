import CannasHarness.Chapter26ActualSOIdentityCayleyChart
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Geometry.Manifold.ChartedSpace

/-! The identity Cayley chart is translated by the genuine left multiplication
homeomorphisms of the original determinant-one real orthogonal matrices. -/

namespace CannasHarness.Smooth.Ch26Orthogonal

open Set Function Matrix
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Left multiplication by the genuine SO matrix, with its actual
subgroup multiplication and the inherited matrix topology. -/
def soLeftMulHomeo (g : ActualSO n) : ActualSO n ≃ₜ ActualSO n where
  toFun Q := g*Q
  invFun Q := g⁻¹*Q
  left_inv Q := by simp
  right_inv Q := by simp
  continuous_toFun := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun Q : ActualSO n => g.val*Q.val)
    exact continuous_const.mul continuous_subtype_val
  continuous_invFun := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun Q : ActualSO n => (g⁻¹).val*Q.val)
    exact continuous_const.mul continuous_subtype_val

/-- The genuine Cayley chart centered at g, before specifying any
manifold or Lie group structure. -/
def soTranslatedCayleyChart (g : ActualSO n) : OpenPartialHomeomorph (ActualSO n) (ActualSkew n) :=
  (soLeftMulHomeo g).symm.toOpenPartialHomeomorph.trans (actualSOIdentityCayleyChart n)

theorem soTranslatedCayleyChart_apply (g Q : ActualSO n) :
    soTranslatedCayleyChart g Q = soCayleyToSkew (g⁻¹*Q) := rfl

theorem soTranslatedCayleyChart_symm_apply (g : ActualSO n) (A : ActualSkew n) :
    (soTranslatedCayleyChart g).symm A = g*soCayleyFromSkew A := rfl

theorem soTranslatedCayleyChart_source (g Q : ActualSO n) :
    Q ∈ (soTranslatedCayleyChart g).source ↔ g⁻¹*Q ∈ soCayleyGroupPatch n := by
  simp [soTranslatedCayleyChart,soLeftMulHomeo,actualSOIdentityCayleyChart]

theorem soTranslatedCayleyChart_target (g : ActualSO n) :
    (soTranslatedCayleyChart g).target = soCayleySkewPatch n := by
  simp [soTranslatedCayleyChart,actualSOIdentityCayleyChart]

theorem soTranslatedCayleyChart_mem_center (g : ActualSO n) :
    g ∈ (soTranslatedCayleyChart g).source := by
  rw [soTranslatedCayleyChart_source,inv_mul_cancel]
  exact soCayley_one_mem

theorem soTranslatedCayleyChart_center_zero (g : ActualSO n) :
    soTranslatedCayleyChart g g = 0 := by
  rw [soTranslatedCayleyChart_apply,inv_mul_cancel]
  exact (actualSOIdentityCayleyChart_at_one (n := n)).2

theorem soTranslatedCayleyChart_zero_center (g : ActualSO n) :
    (soTranslatedCayleyChart g).symm 0 = g := by
  rw [← soTranslatedCayleyChart_center_zero g]
  exact (soTranslatedCayleyChart g).left_inv (soTranslatedCayleyChart_mem_center g)

/-- Atlas on the original SO subtype with its existing topology and the
literal skew-real model. The chart at each g is actual left translation. -/
@[implicit_reducible]
def actualSOTranslatedCayleyAtlas (n : Type*) [Fintype n] [DecidableEq n] :
    ChartedSpace (ActualSkew n) (ActualSO n) where
  atlas := Set.range (soTranslatedCayleyChart (n := n))
  chartAt := soTranslatedCayleyChart
  mem_chart_source := soTranslatedCayleyChart_mem_center
  chart_mem_atlas := mem_range_self

#print axioms soLeftMulHomeo
#print axioms soTranslatedCayleyChart
#print axioms actualSOTranslatedCayleyAtlas

end
end CannasHarness.Smooth.Ch26Orthogonal
