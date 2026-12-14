import CannasHarness.Chapter26ActualSUAmbientTangentDerivative
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! The actual left-invariant-field Lie bracket of the original SU group
becomes the stored complex skew-Hermitian matrix commutator under the
real matrix inclusion derivative, with no scalar factor. -/

namespace CannasHarness.Smooth.Ch26SpecialUnitary

open Set Function Filter Matrix IsManifold VectorField
open scoped Matrix.Norms.Operator ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
noncomputable section

attribute [local instance] actualSUChosenNormalAtlas actualSUChosenNormalManifold
  actualSUChosenNativeLieGroup actualSUSkewTraceModel_complete

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
local notation "G" => Matrix.specialUnitaryGroup n ℂ
local notation "S" => ActualSU n
local notation "Mat" => Matrix n n ℂ
local notation "IS" => 𝓘(ℝ,S)
local notation "IM" => 𝓘(ℝ,Mat)
local notation "𝔰" => GroupLieAlgebra IS G

local instance actualSU_native_three : LieGroup IS (minSmoothness ℝ 3) G := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

local instance actualSU_manifold_two : IsManifold IS 2 G :=
  IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

/-- These are the actual chart-coordinate fields used in the definition of
the group tangent bracket, not substitute fields on unrelated matrices. -/
def suUnitCoordinateField (v : 𝔰) (A : S) : S :=
  mpullbackWithin IS IS (extChartAt IS (1:G)).symm (mulInvariantVectorField v) (range IS) A

theorem suUnitCoordinateField_at_zero (v : 𝔰) :
    suUnitCoordinateField v (0:S) = (show S from v) := by
  let c := extChartAt IS (1:G)
  let F : S →L[ℝ] S := mfderivWithin IS IS c.symm (range IS) (0:S)
  have hF : F = ContinuousLinearMap.id ℝ S := by
    have h := mfderivWithin_range_extChartAt_symm (I := IS) (x := (1:G))
    rw [suUnitExtChart_at_one] at h
    exact h
  have hq : c.symm (0:S) = (1:G) := by
    change (extChartAt IS (1:G)).symm 0 = 1
    rw [← suUnitExtChart_at_one (n := n)]
    exact extChartAt_to_inv (I := IS) (x := (1:G))
  have hV := congrArg (fun g : G => (show S from mulInvariantVectorField v g)) hq
  have h₁ : (show S from mulInvariantVectorField v (1:G)) = (show S from v) := by
    unfold mulInvariantVectorField
    have hone : (fun q : G => (1:G)*q) = id := funext fun q => one_mul q
    rw [hone,mfderiv_id]
    rfl
  change F.inverse (show S from mulInvariantVectorField v (c.symm 0)) = (show S from v)
  rw [hF,ContinuousLinearMap.inverse_id,ContinuousLinearMap.id_apply,hV,h₁]

theorem suUnitCoordinateField_differentiable (v : 𝔰) :
    DifferentiableAt ℝ (suUnitCoordinateField v) (0:S) := by
  have hg := mdifferentiableAt_mulInvariantVectorField (I := IS) (g := (1:G)) v
  have hp := (hg.mdifferentiableWithinAt (s := (Set.univ : Set G))).differentiableWithinAt_mpullbackWithin_vectorField
  unfold suUnitCoordinateField
  rw [ModelWithCorners.range_eq_univ]
  simpa only [Set.preimage_univ,Set.univ_inter,ModelWithCorners.range_eq_univ,
    differentiableWithinAt_univ,suUnitExtChart_at_one] using hp

/-- On the true chart domain, the coordinate field and the ambient
left-invariant field are related by the genuine matrix parametrization. -/
theorem suUnitCoordinateField_ambient_relationship (v : 𝔰) (A : S)
    (hA : A ∈ (extChartAt IS (1:G)).target) :
    fderiv ℝ (suNativeMatrixInUnitChart (n := n)) A (suUnitCoordinateField v A) =
      suNativeMatrixInUnitChart A * (show S from v).val := by
  let c := extChartAt IS (1:G)
  let q := c.symm A
  let J := suNativeMatrixReadout (n := n)
  have hr : range IS = Set.univ := ModelWithCorners.range_eq_univ IS
  have hCw := mdifferentiableWithinAt_extChartAt_symm hA
  rw [hr,mdifferentiableWithinAt_univ] at hCw
  have hC : MDifferentiableAt IS IS c.symm A := hCw
  have hi := isInvertible_mfderivWithin_extChartAt_symm hA
  rw [hr,mfderivWithin_univ] at hi
  have hInv : (mfderiv IS IS c.symm A) (suUnitCoordinateField v A) =
      mulInvariantVectorField v q := by
    rw [suUnitCoordinateField,mpullbackWithin_apply,hr,mfderivWithin_univ]
    exact hi.self_apply_inverse _
  have hJ : MDifferentiableAt IS IM J q :=
    (actualSU_matrix_inclusion_smooth (suActualNormalIndex n) q).mdifferentiableAt (by simp)
  calc
    _ = mfderiv IS IM (J ∘ c.symm) A (suUnitCoordinateField v A) := by
      rw [mfderiv_eq_fderiv]
      rfl
    _ = mfderiv IS IM J q ((mfderiv IS IS c.symm A) (suUnitCoordinateField v A)) :=
      mfderiv_comp_apply A hJ hC _
    _ = _ := by rw [hInv]; exact suMatrixReadout_pushes_leftInvariant q v

theorem suTrueTangentBracket_in_unit_chart (v w : 𝔰) :
    (show S from (⁅v,w⁆ : 𝔰)) =
      VectorField.lieBracket ℝ (suUnitCoordinateField v) (suUnitCoordinateField w) (0:S) := by
  let c := extChartAt IS (1:G)
  let F : S →L[ℝ] S := mfderiv IS IS c (1:G)
  have hF : F = ContinuousLinearMap.id ℝ S :=
    mfderiv_extChartAt_self (I := IS) (x := (1:G))
  have hU : c.symm ⁻¹' (Set.univ : Set G) ∩ range IS = Set.univ := by
    rw [Set.preimage_univ,Set.univ_inter,ModelWithCorners.range_eq_univ]
  rw [GroupLieAlgebra.bracket_def,← mlieBracketWithin_univ,mlieBracketWithin_apply]
  change F.inverse (lieBracketWithin ℝ (suUnitCoordinateField v) (suUnitCoordinateField w)
      (c.symm ⁻¹' (Set.univ : Set G) ∩ range IS) (c (1:G))) = _
  rw [hF,ContinuousLinearMap.inverse_id,ContinuousLinearMap.id_apply,
    hU,lieBracketWithin_univ,show c (1:G) = 0 from suUnitExtChart_at_one]

/-- The real derivative of matrix inclusion sends the true SU tangent
bracket to the usual complex-matrix commutator AB−BA. -/
theorem actualSU_native_tangent_matches_commutator (v w : 𝔰) :
    (show S from (⁅v,w⁆ : 𝔰)).val =
      (show S from v).val*(show S from w).val -
      (show S from w).val*(show S from v).val := by
  let F := suNativeMatrixInUnitChart (n := n)
  let V := suUnitCoordinateField v
  let W := suUnitCoordinateField w
  let J := (suSubmodule n).subtypeL
  have hF : ContDiffAt ℝ ∞ F (0:S) := suReadout_unit_chart_smooth
  have hF' : HasFDerivAt F J (0:S) := suReadout_unit_chart_derivative
  have hV : DifferentiableAt ℝ V 0 := suUnitCoordinateField_differentiable v
  have hW : DifferentiableAt ℝ W 0 := suUnitCoordinateField_differentiable w
  have hp (u : 𝔰) :
      (fun x : S => fderiv ℝ F x (suUnitCoordinateField u x)) =ᶠ[𝓝 (0:S)]
        (fun x : S => F x * (show S from u).val) := by
    have hmem : (extChartAt IS (1:G)).target ∈ 𝓝 (0:S) := by
      rw [← suUnitExtChart_at_one (n := n)]
      exact extChartAt_target_mem_nhds (1:G)
    filter_upwards [hmem] with x hx
    exact suUnitCoordinateField_ambient_relationship u x hx
  have hcalc := VectorField.fderiv_apply_lieBracket (V := V) (W := W) hF
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top) hW hV
  have hV0 : V (0:S) = (show S from v) := suUnitCoordinateField_at_zero v
  have hW0 : W (0:S) = (show S from w) := suUnitCoordinateField_at_zero w
  have hQ (u : 𝔰) :
      fderiv ℝ (fun x : S => F x * (show S from u).val) 0 =
        (suAmbientRightLinear (show S from u).val).comp J := by
    have hcomp := (suAmbientRightLinear (show S from u).val).hasFDerivAt.comp (0:S) hF'
    exact hcomp.fderiv
  change fderiv ℝ F 0 (VectorField.lieBracket ℝ V W 0) =
    fderiv ℝ (fun x : S => fderiv ℝ F x (suUnitCoordinateField w x)) 0 (V 0) -
      fderiv ℝ (fun x : S => fderiv ℝ F x (suUnitCoordinateField v x)) 0 (W 0) at hcalc
  rw [hF'.fderiv,(hp v).fderiv_eq,(hp w).fderiv_eq,hQ v,hQ w,hV0,hW0] at hcalc
  rw [← suTrueTangentBracket_in_unit_chart v w] at hcalc
  exact hcalc

/-- The literal derivative into matrices, viewed with codomain the
actual skew matrix subspace, is a real Lie algebra equivalence. -/
def actualSUTangentMatrixLieEquiv : 𝔰 ≃ₗ⁅ℝ⁆ S := by
  let e : 𝔰 ≃ₗ[ℝ] S := LinearEquiv.refl ℝ S
  refine { toLieHom := { toLinearMap := e.toLinearMap, map_lie' := ?_ }
           invFun := e.symm
           left_inv := e.left_inv
           right_inv := e.right_inv }
  intro v w
  apply Subtype.ext
  exact actualSU_native_tangent_matches_commutator v w

theorem actualSUTangentMatrixLieEquiv_is_inclusion_derivative (v : 𝔰) :
    (actualSUTangentMatrixLieEquiv v).val =
      mfderiv IS IM (suNativeMatrixReadout (n := n)) (1:G) v := by
  rw [suMatrixReadout_mfderiv_at_one]
  rfl

#print axioms suUnitCoordinateField_differentiable
#print axioms suUnitCoordinateField_ambient_relationship
#print axioms suTrueTangentBracket_in_unit_chart
#print axioms actualSU_native_tangent_matches_commutator
#print axioms actualSUTangentMatrixLieEquiv
#print axioms actualSUTangentMatrixLieEquiv_is_inclusion_derivative

end
end CannasHarness.Smooth.Ch26SpecialUnitary
