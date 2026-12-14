import CannasHarness.Chapter26ActualSONativeLieGroup
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! The genuine differential of the actual matrix inclusion,
and its genuine pushforward of Mathlib's left-invariant fields.
The unscaled Cayley chart requires a factor of two. -/

namespace CannasHarness.Smooth.Ch26Orthogonal

open Set Function Filter Matrix IsManifold
open scoped Matrix.Norms.Operator ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
noncomputable section

attribute [local instance] actualSOTranslatedCayleyAtlas actualSOTranslatedCayleyManifold
  actualSO_native_lieGroup

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "G" => ActualSO n
local notation "S" => ActualSkew n
local notation "Mat" => Matrix n n ℝ
local notation "IS" => 𝓘(ℝ,S)
local notation "IM" => 𝓘(ℝ,Mat)
local notation "𝔰" => GroupLieAlgebra IS G

/-- The same matrix readout used by the actual Lie group package. -/
def soNativeMatrixReadout (g : G) : Mat := g.val

def soNativeMatrixInUnitChart (A : S) : Mat :=
  soNativeMatrixReadout ((extChartAt IS (1:G)).symm A)

theorem soUnitExtChart_at_one : extChartAt IS (1:G) (1:G) = 0 :=
  soTranslatedCayleyChart_center_zero (1:G)

theorem soUnitExtChart_target :
    (extChartAt IS (1:G)).target = soCayleySkewPatch n := by
  rw [extChartAt_target]
  change id ⁻¹' (soTranslatedCayleyChart (1:G)).target ∩ Set.range id = _
  rw [Set.preimage_id,Set.range_id,Set.inter_univ,soTranslatedCayleyChart_target]

theorem soReadout_unit_chart_smooth :
    ContDiffAt ℝ ∞ (soNativeMatrixInUnitChart (n := n)) (0:S) := by
  change ContDiffAt ℝ ∞ (fun A : S => ((soTranslatedCayleyChart (1:G)).symm A).val) 0
  exact soTranslatedCayleyChart_ambient_parametrization_smooth (1:G) 0 (by
    rw [soTranslatedCayleyChart_target]
    exact soCayley_zero_mem)

theorem soReadout_unit_chart_derivative :
    HasFDerivAt (soNativeMatrixInUnitChart (n := n)) ((2:ℝ) • (actualSkewMatrices n).subtypeL) (0:S) := by
  have he : soNativeMatrixInUnitChart (n := n) =
      (fun A : S => ((actualSOIdentityCayleyChart n).symm A).val) := by
    funext A
    change ((soTranslatedCayleyChart (1:G)).symm A).val = _
    rw [soTranslatedCayleyChart_symm_apply,one_mul]
    rfl
  rw [he]
  exact actualSO_cayley_parametrization_at_zero

theorem soMatrixReadout_mfderiv_at_one :
    mfderiv IS IM (soNativeMatrixReadout (n := n)) (1:G) =
      ((2:ℝ) • (actualSkewMatrices n).subtypeL) := by
  have hd : MDifferentiableAt IS IM (soNativeMatrixReadout (n := n)) (1:G) :=
    (actualSO_matrix_inclusion_smooth (n := n) (1:G)).mdifferentiableAt (by simp)
  rw [hd.mfderiv,ModelWithCorners.range_eq_univ,fderivWithin_univ,soUnitExtChart_at_one]
  have he : writtenInExtChartAt IS IM (1:G) (soNativeMatrixReadout (n := n)) =
      soNativeMatrixInUnitChart (n := n) := by
    funext A
    simp [writtenInExtChartAt,soNativeMatrixInUnitChart]
  rw [he]
  exact soReadout_unit_chart_derivative.fderiv

/-- True left multiplication by an ambient matrix as a continuous linear map. -/
def soAmbientLeftLinear (A : Mat) : Mat →L[ℝ] Mat :=
  ContinuousLinearMap.mul ℝ Mat A

/-- True right multiplication by an ambient matrix as a continuous linear map. -/
def soAmbientRightLinear (A : Mat) : Mat →L[ℝ] Mat :=
  (ContinuousLinearMap.mul ℝ Mat).flip A

theorem soAmbientLeftLinear_apply (A B : Mat) : soAmbientLeftLinear A B = A*B := rfl
theorem soAmbientRightLinear_apply (A B : Mat) : soAmbientRightLinear A B = B*A := rfl

theorem soAmbientLeftLinear_mfderiv (A B : Mat) :
    mfderiv IM IM (soAmbientLeftLinear A) B = soAmbientLeftLinear A :=
  (soAmbientLeftLinear A).hasFDerivAt.hasMFDerivAt.mfderiv

/-- Pushforward of Mathlib's actual invariant field under the actual
matrix inclusion, obtained only by differentiating the true ambient
multiplication identity. -/
theorem soMatrixReadout_pushes_leftInvariant (g : G) (v : 𝔰) :
    mfderiv IS IM (soNativeMatrixReadout (n := n)) g (mulInvariantVectorField v g) =
      g.val * ((2:ℝ) • (show S from v).val) := by
  let J := soNativeMatrixReadout (n := n)
  let L : G → G := (g * ·)
  let ℒ : Mat →L[ℝ] Mat := soAmbientLeftLinear g.val
  have hJ (q : G) : MDifferentiableAt IS IM J q :=
    (actualSO_matrix_inclusion_smooth (n := n) q).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt IS IS L (1:G) :=
    (contMDiff_mul_left (I := IS) (n := ∞) (a := g)).contMDiffAt.mdifferentiableAt (by simp)
  have hℒ : MDifferentiableAt IM IM ℒ (J (1:G)) :=
    ℒ.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have heL : L (1:G) = g := mul_one g
  have he : J ∘ L = ℒ ∘ J := rfl
  calc
    _ = mfderiv IS IM (J ∘ L) (1:G) v :=
      (mfderiv_comp_apply_of_eq (1:G) (hJ g) hL heL v).symm
    _ = mfderiv IS IM (ℒ ∘ J) (1:G) v := by rw [he]
    _ = mfderiv IM IM ℒ (J (1:G)) (mfderiv IS IM J (1:G) v) :=
      mfderiv_comp_apply _ hℒ (hJ (1:G)) v
    _ = _ := by
      rw [show mfderiv IM IM ℒ (J (1:G)) = ℒ from soAmbientLeftLinear_mfderiv _ _,
        show mfderiv IS IM J (1:G) = _ from soMatrixReadout_mfderiv_at_one]
      rfl

#print axioms soReadout_unit_chart_derivative
#print axioms soMatrixReadout_mfderiv_at_one
#print axioms soMatrixReadout_pushes_leftInvariant

end
end CannasHarness.Smooth.Ch26Orthogonal
