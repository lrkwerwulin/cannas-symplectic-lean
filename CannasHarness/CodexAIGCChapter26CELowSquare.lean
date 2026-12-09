import CannasHarness.CodexAIGCChapter26CELowDegree
import Mathlib.Geometry.Manifold.GroupLieAlgebra

/-! §26.2 PDF173:b004: the two genuine low-degree CE composites vanish.
The Jacobi law comes from the native tangent Lie algebra, not a supplied
Chevalley differential structure. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch26CEH1

variable {D G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)
local notation "br" => lieBracketAtUnit (G := G)

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- The harness bracket is literally Mathlib's native tangent Lie bracket. -/
theorem lieBracketAtUnit_eq_groupLieAlgebra (x y : GroupLieAlgebra ID G) :
    (br x y : D) = (⁅x,y⁆ : GroupLieAlgebra ID G) := rfl

local instance ch26CELieGroup3 : LieGroup ID (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := (∞ : WithTop ℕ∞)) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)

variable [FiniteDimensional ℝ D]

/-- The signed Jacobi combination appearing on degree-one CE cochains. -/
theorem lieBracketAtUnit_CE_jacobi (x y z : D) :
    br (br x y) z - br (br x z) y + br (br y z) x = 0 := by
  let X : GroupLieAlgebra ID G := x
  let Y : GroupLieAlgebra ID G := y
  let Z : GroupLieAlgebra ID G := z
  have h : ⁅⁅X,Y⁆,Z⁆ - ⁅⁅X,Z⁆,Y⁆ + ⁅⁅Y,Z⁆,X⁆ = 0 := by
    have h1 : ⁅⁅X,Y⁆,Z⁆ = -⁅Z,⁅X,Y⁆⁆ := (lie_skew (L := GroupLieAlgebra ID G) ⁅X,Y⁆ Z).symm
    have h2 : ⁅⁅X,Z⁆,Y⁆ = ⁅Y,⁅Z,X⁆⁆ := by
      calc
        ⁅⁅X,Z⁆,Y⁆ = -⁅Y,⁅X,Z⁆⁆ := (lie_skew (L := GroupLieAlgebra ID G) ⁅X,Z⁆ Y).symm
        _ = ⁅Y,⁅Z,X⁆⁆ := (lie_neg Y ⁅X,Z⁆).symm.trans (congrArg (fun u => ⁅Y,u⁆) (lie_skew Z X))
    have h3 : ⁅⁅Y,Z⁆,X⁆ = -⁅X,⁅Y,Z⁆⁆ := (lie_skew (L := GroupLieAlgebra ID G) ⁅Y,Z⁆ X).symm
    rw [h1,h2,h3]
    have hJ : ⁅X,⁅Y,Z⁆⁆ + ⁅Y,⁅Z,X⁆⁆ + ⁅Z,⁅X,Y⁆⁆ = 0 := lie_jacobi X Y Z
    calc
      -⁅Z,⁅X,Y⁆⁆ - ⁅Y,⁅Z,X⁆⁆ + -⁅X,⁅Y,Z⁆⁆ =
          -(⁅X,⁅Y,Z⁆⁆ + ⁅Y,⁅Z,X⁆⁆ + ⁅Z,⁅X,Y⁆⁆) := by abel
      _ = 0 := by rw [hJ,neg_zero]
  exact h

omit [FiniteDimensional ℝ D] in
/-- The operator on two-cochains has the printed three-term sign convention. -/
theorem nativeCETwo_apply (a : Ch26ChevalleyCochain D 2) (v : Fin 3 → D) :
    nativeCETwo G a v =
      -a ![br (v 0) (v 1),v 2] + a ![br (v 0) (v 2),v 1] -
        a ![br (v 1) (v 2),v 0] := rfl

omit [FiniteDimensional ℝ D] in
/-- The CE square from degree zero vanishes because its first arrow is zero. -/
theorem nativeCEOne_comp_zero :
    (nativeCEOne (D := D) G).comp nativeCEZero = 0 := by
  rw [nativeCEZero,LinearMap.comp_zero]

/-- The actual degree-one CE square vanishes by native tangent Jacobi. -/
theorem nativeCETwo_comp_one :
    (nativeCETwo (D := D) G).comp (nativeCEOne G) = 0 := by
  ext a v
  obtain ⟨c,rfl⟩ := covectorEquiv.surjective a
  change nativeCETwo G (nativeCEOne G (covectorEquiv c)) v = 0
  rw [nativeCETwo_apply,nativeCEOne_apply,nativeCEOne_apply,nativeCEOne_apply]
  let x := v 0
  let y := v 1
  let z := v 2
  change -(-c (br (br x y) z)) + -c (br (br x z) y) - -c (br (br y z) x) = 0
  have h := congrArg c (lieBracketAtUnit_CE_jacobi (G := G) x y z)
  rw [map_zero,map_add,map_sub] at h
  linarith

#print axioms lieBracketAtUnit_eq_groupLieAlgebra
#print axioms lieBracketAtUnit_CE_jacobi
#print axioms nativeCEOne_comp_zero
#print axioms nativeCETwo_comp_one
end CannasHarness.Smooth.Ch26CEH1
