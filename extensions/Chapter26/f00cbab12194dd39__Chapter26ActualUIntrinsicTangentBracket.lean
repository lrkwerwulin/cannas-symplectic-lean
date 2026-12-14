import CannasHarness.Chapter26ActualUAmbientTangentDerivative
import CannasHarness.Chapter26ActualProductIntrinsicPerfect
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! The genuine matrix inclusion derivative sends the intrinsic
U(n) tangent bracket to the literal AB−BA commutator. Reuse the
general, independently checked unit-chart bracket formula. -/

namespace CannasHarness.Smooth.Ch26FullUnitary

open Set Function Filter Matrix IsManifold VectorField Ch26LieGroupProduct
open scoped Matrix.Norms.Operator ContDiff Manifold Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold
  actualU_native_lieGroup actualURealSkew_complete

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "G" => Matrix.unitaryGroup n ℂ
local notation "K" => URealSkew n
local notation "Mat" => Matrix n n ℂ
local notation "IU" => 𝓘(ℝ,K)
local notation "IM" => 𝓘(ℝ,Mat)
local notation "𝔲" => GroupLieAlgebra IU G

private def uUnitCoordinateField (v : 𝔲) : K → K := groupUnitChartField IU v

private theorem uUnitCoordinateField_at_zero (v : 𝔲) :
    uUnitCoordinateField v (0:K) = (show K from v) := by
  have hq : (extChartAt IU (1:G)).symm (0:K) = (1:G) := by
    rw [← uUnitExtChart_at_one (n:=n)]
    exact extChartAt_to_inv (I := IU) (x := (1:G))
  have hbase : (show K from mulInvariantVectorField v (1:G)) = (show K from v) := by
    unfold mulInvariantVectorField
    have hone : (fun q : G => (1:G)*q) = id := funext fun q => one_mul q
    rw [hone,mfderiv_id]
    rfl
  have h := mfderivWithin_extChartAt_symm_inverse_apply (I := IU) (x := (1:G))
    (mulInvariantVectorField v (1:G))
  rw [ModelWithCorners.range_eq_univ,mfderivWithin_univ,uUnitExtChart_at_one] at h
  unfold uUnitCoordinateField groupUnitChartField
  rw [mpullback_apply]
  change (mfderiv IU IU (extChartAt IU (1:G)).symm (0:K)).inverse
    (show K from mulInvariantVectorField v ((extChartAt IU (1:G)).symm 0)) = _
  rw [congrArg (fun q : G => (show K from mulInvariantVectorField v q)) hq]
  exact h.trans hbase

private theorem uUnitCoordinateField_differentiable (v : 𝔲) :
    DifferentiableAt ℝ (uUnitCoordinateField v) (0:K) := by
  have h := groupUnitChartField_differentiable IU v
  rwa [uUnitExtChart_at_one] at h

private theorem uUnitCoordinateField_ambient_relationship (v : 𝔲) (X : K)
    (hX : X ∈ (extChartAt IU (1:G)).target) :
    fderiv ℝ (uNativeMatrixInUnitChart (n:=n)) X (uUnitCoordinateField v X) =
      uNativeMatrixInUnitChart X * (show K from v).val := by
  let c := extChartAt IU (1:G)
  let q := c.symm X
  let J := uNativeMatrixReadout (n:=n)
  have hr : range IU = Set.univ := ModelWithCorners.range_eq_univ IU
  have hCw := mdifferentiableWithinAt_extChartAt_symm hX
  rw [hr,mdifferentiableWithinAt_univ] at hCw
  have hC : MDifferentiableAt IU IU c.symm X := hCw
  have hi := isInvertible_mfderivWithin_extChartAt_symm hX
  rw [hr,mfderivWithin_univ] at hi
  have hInv : (mfderiv IU IU c.symm X) (uUnitCoordinateField v X) =
      mulInvariantVectorField v q := by
    rw [uUnitCoordinateField,groupUnitChartField,mpullback_apply]
    exact hi.self_apply_inverse _
  have hJ : MDifferentiableAt IU IM J q :=
    (actualU_matrix_inclusion_smooth q).mdifferentiableAt (by simp)
  calc
    _ = mfderiv IU IM (J ∘ c.symm) X (uUnitCoordinateField v X) := by
      rw [mfderiv_eq_fderiv]
      rfl
    _ = mfderiv IU IM J q ((mfderiv IU IU c.symm X) (uUnitCoordinateField v X)) :=
      mfderiv_comp_apply X hJ hC _
    _ = _ := by rw [hInv]; exact uMatrixReadout_pushes_leftInvariant q v

private theorem uTrueTangentBracket_in_unit_chart (v w : 𝔲) :
    (show K from (⁅v,w⁆ : 𝔲)) =
      VectorField.lieBracket ℝ (uUnitCoordinateField v) (uUnitCoordinateField w) (0:K) := by
  have h := groupTangentBracket_chart_formula IU v w
  rwa [uUnitExtChart_at_one] at h

/-- The original AB−BA sign for the intrinsic bracket of the actual
smooth unitary group. The ambient map is the original matrix inclusion. -/
theorem actualU_native_tangent_matches_commutator (v w : 𝔲) :
    (show K from (⁅v,w⁆ : 𝔲)).val =
      (show K from v).val * (show K from w).val -
      (show K from w).val * (show K from v).val := by
  let F := uNativeMatrixInUnitChart (n:=n)
  let V := uUnitCoordinateField v
  let W := uUnitCoordinateField w
  let J := (uSkewModel n).subtypeL
  have hF : ContDiffAt ℝ ∞ F (0:K) := uReadout_unit_chart_smooth
  have hF' : HasFDerivAt F J (0:K) := uReadout_unit_chart_derivative
  have hV : DifferentiableAt ℝ V 0 := uUnitCoordinateField_differentiable v
  have hW : DifferentiableAt ℝ W 0 := uUnitCoordinateField_differentiable w
  have hp (u : 𝔲) :
      (fun x : K => fderiv ℝ F x (uUnitCoordinateField u x)) =ᶠ[𝓝 (0:K)]
        (fun x : K => F x * (show K from u).val) := by
    have hmem : (extChartAt IU (1:G)).target ∈ 𝓝 (0:K) := by
      rw [← uUnitExtChart_at_one (n:=n)]
      exact extChartAt_target_mem_nhds (1:G)
    filter_upwards [hmem] with x hx
    exact uUnitCoordinateField_ambient_relationship u x hx
  have hcalc := VectorField.fderiv_apply_lieBracket (V := V) (W := W) hF
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top) hW hV
  have hV0 : V (0:K) = (show K from v) := uUnitCoordinateField_at_zero v
  have hW0 : W (0:K) = (show K from w) := uUnitCoordinateField_at_zero w
  have hQ (u : 𝔲) :
      fderiv ℝ (fun x : K => F x * (show K from u).val) 0 =
        (uAmbientRightLinear (show K from u).val).comp J :=
    ((uAmbientRightLinear (show K from u).val).hasFDerivAt.comp (0:K) hF').fderiv
  change fderiv ℝ F 0 (VectorField.lieBracket ℝ V W 0) =
    fderiv ℝ (fun x : K => fderiv ℝ F x (uUnitCoordinateField w x)) 0 (V 0) -
      fderiv ℝ (fun x : K => fderiv ℝ F x (uUnitCoordinateField v x)) 0 (W 0) at hcalc
  rw [hF'.fderiv,(hp v).fderiv_eq,(hp w).fderiv_eq,hQ v,hQ w,hV0,hW0] at hcalc
  rw [← uTrueTangentBracket_in_unit_chart v w] at hcalc
  exact hcalc

#print axioms uUnitCoordinateField_ambient_relationship
#print axioms actualU_native_tangent_matches_commutator

end
end CannasHarness.Smooth.Ch26FullUnitary
