import CannasHarness.Chapter26ActualSO2LieAtlas
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.LinearAlgebra.Span.Basic

/-! The genuine tangent Lie algebra of the compact SO(2) matrix group is
a nonzero line. Its commutators all vanish, contrary to the printed
case SO(n) for n>1 in §26.3. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold
open Set
namespace CannasHarness.Smooth.Ch26Orthogonal

attribute [local instance] actualSO2Atlas actualSO2Manifold actualSO2LieGroup
local notation "ID" => 𝓘(ℝ,SO2Model)
abbrev SO2TangentLie := GroupLieAlgebra ID ActualSO2

def actualSO2Coordinate (x : SO2TangentLie) : ℝ := (show SO2Model from x) 0

def actualSO2ModelGenerator : SO2TangentLie := EuclideanSpace.single 0 1

private theorem actualSO2ModelGenerator_coordinate : actualSO2Coordinate actualSO2ModelGenerator = 1 := by
  change EuclideanSpace.single (0 : Fin 1) (1 : ℝ) 0 = 1
  simp

theorem actualSO2_nonzero_generator : actualSO2ModelGenerator ≠ 0 := by
  intro h
  have hv := congrArg actualSO2Coordinate h
  rw [actualSO2ModelGenerator_coordinate] at hv
  change (1 : ℝ) = 0 at hv
  exact one_ne_zero hv

private theorem actualSO2_vector_eq_smul (x : SO2TangentLie) :
    x = actualSO2Coordinate x • actualSO2ModelGenerator := by
  change (show SO2Model from x) = actualSO2Coordinate x • (show SO2Model from actualSO2ModelGenerator)
  ext i
  fin_cases i
  change actualSO2Coordinate x = actualSO2Coordinate x * actualSO2Coordinate actualSO2ModelGenerator
  rw [actualSO2ModelGenerator_coordinate,mul_one]

/-- The actual manifold Lie bracket of SO(2), not an externally assigned
commutative bracket, vanishes on the true identity tangent space. -/
theorem actualSO2_lie_bracket_zero (x y : SO2TangentLie) : ⁅x,y⁆ = 0 := by
  letI : LieGroup ID (minSmoothness ℝ 3) ActualSO2 := LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)
  nth_rw 1 [actualSO2_vector_eq_smul x,actualSO2_vector_eq_smul y]
  rw [smul_lie,lie_smul,lie_self,smul_zero,smul_zero]

/-- In the author's specified convention for compact Lie groups, the
original compact determinant-one orthogonal matrix group at n=2 is
not semisimple. -/
theorem actual_SO2_original_example_refuted :
    CompactSpace ActualSO2 ∧
      Submodule.span ℝ (range (fun xy : SO2TangentLie × SO2TangentLie =>
        (⁅xy.1,xy.2⁆ : SO2TangentLie))) ≠ ⊤ := by
  refine ⟨actualSO2Compact,?_⟩
  let S := Submodule.span ℝ (range (fun xy : SO2TangentLie × SO2TangentLie =>
    (⁅xy.1,xy.2⁆ : SO2TangentLie)))
  have hbot : S ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro x ⟨⟨a,b⟩,rfl⟩
    change (⁅a,b⁆ : SO2TangentLie) ∈ (⊥ : Submodule ℝ SO2TangentLie)
    rw [actualSO2_lie_bracket_zero]
    exact (⊥ : Submodule ℝ SO2TangentLie).zero_mem
  intro h
  change S = ⊤ at h
  have hm : actualSO2ModelGenerator ∈ S := by
    rw [h]
    exact Submodule.mem_top
  have hz := hbot hm
  have he : actualSO2ModelGenerator = 0 := by simpa only [Submodule.mem_bot] using hz
  exact actualSO2_nonzero_generator he

#print axioms actualSO2_nonzero_generator
#print axioms actualSO2_lie_bracket_zero
#print axioms actual_SO2_original_example_refuted
end CannasHarness.Smooth.Ch26Orthogonal
