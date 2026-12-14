import CannasHarness.Chapter26ActualSOAmbientTangentDerivative
import CannasHarness.Chapter26ActualOrthogonalNativeLieAlgebra
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! The Lie bracket of the genuine left-invariant fields on the native SO
manifold becomes the actual skew-real matrix commutator after the genuine
differential of matrix inclusion, i.e. twice the Cayley chart vector. -/

namespace CannasHarness.Smooth.Ch26Orthogonal

open Set Function Filter Matrix IsManifold VectorField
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

theorem actualSkew_complete : CompleteSpace S := by
  apply IsComplete.completeSpace_coe
  have H : IsClosed {A : Mat | Aᵀ = -A} :=
    isClosed_eq (soTransposeContinuousLinear n).continuous continuous_neg
  exact H.isComplete

attribute [local instance] actualSkew_complete

local instance actualSO_native_three : LieGroup IS (minSmoothness ℝ 3) G := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

local instance actualSO_manifold_two : IsManifold IS 2 G :=
  IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

/-- These are the actual chart-coordinate fields used in the definition of
the group tangent bracket, not substitute fields on unrelated matrices. -/
def soUnitCoordinateField (v : 𝔰) (A : S) : S :=
  mpullbackWithin IS IS (extChartAt IS (1:G)).symm (mulInvariantVectorField v) (range IS) A

theorem soUnitCoordinateField_at_zero (v : 𝔰) :
    soUnitCoordinateField v (0:S) = (show S from v) := by
  let c := extChartAt IS (1:G)
  let F : S →L[ℝ] S := mfderivWithin IS IS c.symm (range IS) (0:S)
  have hF : F = ContinuousLinearMap.id ℝ S := by
    have h := mfderivWithin_range_extChartAt_symm (I := IS) (x := (1:G))
    rw [soUnitExtChart_at_one] at h
    exact h
  have hq : c.symm (0:S) = (1:G) := by
    change (extChartAt IS (1:G)).symm 0 = 1
    rw [← soUnitExtChart_at_one (n := n)]
    exact extChartAt_to_inv (I := IS) (x := (1:G))
  have hV := congrArg (fun g : G => (show S from mulInvariantVectorField v g)) hq
  have h₁ : (show S from mulInvariantVectorField v (1:G)) = (show S from v) := by
    unfold mulInvariantVectorField
    have hone : (fun q : G => (1:G)*q) = id := funext fun q => one_mul q
    rw [hone,mfderiv_id]
    rfl
  change F.inverse (show S from mulInvariantVectorField v (c.symm 0)) = (show S from v)
  rw [hF,ContinuousLinearMap.inverse_id,ContinuousLinearMap.id_apply,hV,h₁]

theorem soUnitCoordinateField_differentiable (v : 𝔰) :
    DifferentiableAt ℝ (soUnitCoordinateField v) (0:S) := by
  have hg := mdifferentiableAt_mulInvariantVectorField (I := IS) (g := (1:G)) v
  have hp := (hg.mdifferentiableWithinAt (s := (Set.univ : Set G))).differentiableWithinAt_mpullbackWithin_vectorField
  unfold soUnitCoordinateField
  rw [ModelWithCorners.range_eq_univ]
  simpa only [Set.preimage_univ,Set.univ_inter,ModelWithCorners.range_eq_univ,
    differentiableWithinAt_univ,soUnitExtChart_at_one] using hp

/-- On the true chart domain, the coordinate field and the ambient
left-invariant field are related by the genuine matrix parametrization. -/
theorem soUnitCoordinateField_ambient_relationship (v : 𝔰) (A : S)
    (hA : A ∈ (extChartAt IS (1:G)).target) :
    fderiv ℝ (soNativeMatrixInUnitChart (n := n)) A (soUnitCoordinateField v A) =
      soNativeMatrixInUnitChart A * ((2:ℝ) • (show S from v).val) := by
  let c := extChartAt IS (1:G)
  let q := c.symm A
  let J := soNativeMatrixReadout (n := n)
  have hr : range IS = Set.univ := ModelWithCorners.range_eq_univ IS
  have hCw := mdifferentiableWithinAt_extChartAt_symm hA
  rw [hr,mdifferentiableWithinAt_univ] at hCw
  have hC : MDifferentiableAt IS IS c.symm A := hCw
  have hi := isInvertible_mfderivWithin_extChartAt_symm hA
  rw [hr,mfderivWithin_univ] at hi
  have hInv : (mfderiv IS IS c.symm A) (soUnitCoordinateField v A) =
      mulInvariantVectorField v q := by
    rw [soUnitCoordinateField,mpullbackWithin_apply,hr,mfderivWithin_univ]
    exact hi.self_apply_inverse _
  have hJ : MDifferentiableAt IS IM J q :=
    (actualSO_matrix_inclusion_smooth (n := n) q).mdifferentiableAt (by simp)
  calc
    _ = mfderiv IS IM (J ∘ c.symm) A (soUnitCoordinateField v A) := by
      rw [mfderiv_eq_fderiv]
      rfl
    _ = mfderiv IS IM J q ((mfderiv IS IS c.symm A) (soUnitCoordinateField v A)) :=
      mfderiv_comp_apply A hJ hC _
    _ = _ := by rw [hInv]; exact soMatrixReadout_pushes_leftInvariant q v

theorem soTrueTangentBracket_in_unit_chart (v w : 𝔰) :
    (show S from (⁅v,w⁆ : 𝔰)) =
      VectorField.lieBracket ℝ (soUnitCoordinateField v) (soUnitCoordinateField w) (0:S) := by
  let c := extChartAt IS (1:G)
  let F : S →L[ℝ] S := mfderiv IS IS c (1:G)
  have hF : F = ContinuousLinearMap.id ℝ S :=
    mfderiv_extChartAt_self (I := IS) (x := (1:G))
  have hU : c.symm ⁻¹' (Set.univ : Set G) ∩ range IS = Set.univ := by
    rw [Set.preimage_univ,Set.univ_inter,ModelWithCorners.range_eq_univ]
  rw [GroupLieAlgebra.bracket_def,← mlieBracketWithin_univ,mlieBracketWithin_apply]
  change F.inverse (lieBracketWithin ℝ (soUnitCoordinateField v) (soUnitCoordinateField w)
      (c.symm ⁻¹' (Set.univ : Set G) ∩ range IS) (c (1:G))) = _
  rw [hF,ContinuousLinearMap.inverse_id,ContinuousLinearMap.id_apply,
    hU,lieBracketWithin_univ,show c (1:G) = 0 from soUnitExtChart_at_one]

/-- The bracket of the native SO group tangent, normalized by the
actual derivative of the Cayley parametrization, is AB−BA. -/
theorem actualSO_native_tangent_matches_commutator (v w : 𝔰) :
    (2:ℝ) • (show S from (⁅v,w⁆ : 𝔰)).val =
      ((2:ℝ) • (show S from v).val)*((2:ℝ) • (show S from w).val) -
      ((2:ℝ) • (show S from w).val)*((2:ℝ) • (show S from v).val) := by
  let F := soNativeMatrixInUnitChart (n := n)
  let V := soUnitCoordinateField v
  let W := soUnitCoordinateField w
  let J := (2:ℝ) • (actualSkewMatrices n).subtypeL
  have hF : ContDiffAt ℝ ∞ F (0:S) := soReadout_unit_chart_smooth
  have hF' : HasFDerivAt F J (0:S) := soReadout_unit_chart_derivative
  have hV : DifferentiableAt ℝ V 0 := soUnitCoordinateField_differentiable v
  have hW : DifferentiableAt ℝ W 0 := soUnitCoordinateField_differentiable w
  have hp (u : 𝔰) :
      (fun x : S => fderiv ℝ F x (soUnitCoordinateField u x)) =ᶠ[𝓝 (0:S)]
        (fun x : S => F x * ((2:ℝ) • (show S from u).val)) := by
    have hmem : (extChartAt IS (1:G)).target ∈ 𝓝 (0:S) := by
      rw [← soUnitExtChart_at_one (n := n)]
      exact extChartAt_target_mem_nhds (1:G)
    filter_upwards [hmem] with x hx
    exact soUnitCoordinateField_ambient_relationship u x hx
  have hcalc := VectorField.fderiv_apply_lieBracket (V := V) (W := W) hF
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top) hW hV
  have hV0 : V (0:S) = (show S from v) := soUnitCoordinateField_at_zero v
  have hW0 : W (0:S) = (show S from w) := soUnitCoordinateField_at_zero w
  have hQ (u : 𝔰) :
      fderiv ℝ (fun x : S => F x * ((2:ℝ) • (show S from u).val)) 0 =
        (soAmbientRightLinear ((2:ℝ) • (show S from u).val)).comp J := by
    have hcomp := (soAmbientRightLinear ((2:ℝ) • (show S from u).val)).hasFDerivAt.comp (0:S) hF'
    exact hcomp.fderiv
  change fderiv ℝ F 0 (VectorField.lieBracket ℝ V W 0) =
    fderiv ℝ (fun x : S => fderiv ℝ F x (soUnitCoordinateField w x)) 0 (V 0) -
      fderiv ℝ (fun x : S => fderiv ℝ F x (soUnitCoordinateField v x)) 0 (W 0) at hcalc
  rw [hF'.fderiv,(hp v).fderiv_eq,(hp w).fderiv_eq,hQ v,hQ w,hV0,hW0] at hcalc
  rw [← soTrueTangentBracket_in_unit_chart v w] at hcalc
  exact hcalc

/-- The literal derivative into matrices, viewed with codomain the
actual skew matrix subspace, is a real Lie algebra equivalence. -/
def actualSOTangentMatrixLieEquiv : 𝔰 ≃ₗ⁅ℝ⁆ S := by
  let e : 𝔰 ≃ₗ[ℝ] S := LinearEquiv.smulOfNeZero ℝ S (2:ℝ) (by norm_num)
  refine { toLieHom := { toLinearMap := e.toLinearMap, map_lie' := ?_ }
           invFun := e.symm
           left_inv := e.left_inv
           right_inv := e.right_inv }
  intro v w
  apply Subtype.ext
  exact actualSO_native_tangent_matches_commutator v w

theorem actualSOTangentMatrixLieEquiv_is_inclusion_derivative (v : 𝔰) :
    (actualSOTangentMatrixLieEquiv v).val =
      mfderiv IS IM (soNativeMatrixReadout (n := n)) (1:G) v := by
  rw [soMatrixReadout_mfderiv_at_one]
  rfl

#print axioms soUnitCoordinateField_differentiable
#print axioms soUnitCoordinateField_ambient_relationship
#print axioms soTrueTangentBracket_in_unit_chart
#print axioms actualSO_native_tangent_matches_commutator
#print axioms actualSOTangentMatrixLieEquiv
#print axioms actualSOTangentMatrixLieEquiv_is_inclusion_derivative

end
end CannasHarness.Smooth.Ch26Orthogonal
