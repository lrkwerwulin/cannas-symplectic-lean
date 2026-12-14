import CannasHarness.Chapter26ActualSpAmbientTangentReadout
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! Identify the actual quaternionic Sp(n) tangent Lie algebra using the
actual left-invariant fields and the proved derivative of its Cayley chart.
The original noncommuting quaternion matrix commutator is the result. -/

namespace CannasHarness.Smooth.Ch26CompactSymplectic

open Set Function Filter Matrix IsManifold VectorField Topology
open scoped Matrix Quaternion ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [local instance] quaternionRealCoordTopology quaternionRealCoordT2Space
  quaternion_realCoordTopologicalRing quaternion_realCoordContinuousStar
  actualSpTranslatedCayleyAtlas actualSpTranslatedCayleyManifold actualSp_native_lieGroup
  actualSpSkewCoordinateComplete

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℍ[ℝ]
local notation "G" => unitary Mat
local notation "K" => (spRealSkewModel n)
local notation "RCoord" => SpRealMatrixCoordinates n
local notation "c" => spRealCoordinateLin n
local notation "IK" => 𝓘(ℝ,K)
local notation "IV" => 𝓘(ℝ,RCoord)
local notation "𝔤" => GroupLieAlgebra IK G

local instance actualSp_native_three : LieGroup IK (minSmoothness ℝ 3) G := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

local instance actualSp_manifold_two : IsManifold IK 2 G :=
  IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

def spUnitCoordinateField (v : 𝔤) (x : K) : K :=
  mpullbackWithin IK IK (extChartAt IK (1:G)).symm (mulInvariantVectorField v) (range IK) x

theorem spUnitCoordinateField_at_zero (v : 𝔤) :
    spUnitCoordinateField v (0:K) = (show K from v) := by
  let e := extChartAt IK (1:G)
  let F : K →L[ℝ] K := mfderivWithin IK IK e.symm (range IK) (0:K)
  have hF : F = ContinuousLinearMap.id ℝ K := by
    have h := mfderivWithin_range_extChartAt_symm (I := IK) (x := (1:G))
    rw [spUnitExtChart_at_one] at h
    exact h
  have hq : e.symm (0:K) = (1:G) := by
    change (extChartAt IK (1:G)).symm 0 = 1
    rw [← spUnitExtChart_at_one (n := n)]
    exact extChartAt_to_inv (I := IK) (x := (1:G))
  have hV := congrArg (fun g : G => (show K from mulInvariantVectorField v g)) hq
  have h₁ : (show K from mulInvariantVectorField v (1:G)) = (show K from v) := by
    unfold mulInvariantVectorField
    have hone : (fun q : G => (1:G)*q) = id := funext fun q => one_mul q
    rw [hone,mfderiv_id]
    rfl
  change F.inverse (show K from mulInvariantVectorField v (e.symm 0)) = (show K from v)
  rw [hF,ContinuousLinearMap.inverse_id,ContinuousLinearMap.id_apply,hV,h₁]

theorem spUnitCoordinateField_differentiable (v : 𝔤) :
    DifferentiableAt ℝ (spUnitCoordinateField v) (0:K) := by
  have hg := mdifferentiableAt_mulInvariantVectorField (I := IK) (g := (1:G)) v
  have hp := (hg.mdifferentiableWithinAt (s := (Set.univ : Set G))).differentiableWithinAt_mpullbackWithin_vectorField
  unfold spUnitCoordinateField
  rw [ModelWithCorners.range_eq_univ]
  simpa only [Set.preimage_univ,Set.univ_inter,ModelWithCorners.range_eq_univ,
    differentiableWithinAt_univ,spUnitExtChart_at_one] using hp

theorem spUnitCoordinateField_ambient_relationship (v : 𝔤) (x : K)
    (hx : x ∈ (extChartAt IK (1:G)).target) :
    fderiv ℝ (spNativeCoordinateInUnitChart (n := n)) x (spUnitCoordinateField v x) =
      spAmbientRightLinear (spCayleyTangentOriginalMatrix (show K from v))
        (spNativeCoordinateInUnitChart x) := by
  let e := extChartAt IK (1:G)
  let q := e.symm x
  let J := spNativeCoordinateReadout (n := n)
  have hr : range IK = Set.univ := ModelWithCorners.range_eq_univ IK
  have hCw := mdifferentiableWithinAt_extChartAt_symm hx
  rw [hr,mdifferentiableWithinAt_univ] at hCw
  have hC : MDifferentiableAt IK IK e.symm x := hCw
  have hi := isInvertible_mfderivWithin_extChartAt_symm hx
  rw [hr,mfderivWithin_univ] at hi
  have hInv : (mfderiv IK IK e.symm x) (spUnitCoordinateField v x) =
      mulInvariantVectorField v q := by
    rw [spUnitCoordinateField,mpullbackWithin_apply,hr,mfderivWithin_univ]
    exact hi.self_apply_inverse _
  have hJ : MDifferentiableAt IK IV J q :=
    (actualSp_coordinate_readout_smooth (n := n) q).mdifferentiableAt (by simp)
  calc
    _ = mfderiv IK IV (J ∘ e.symm) x (spUnitCoordinateField v x) := by
      rw [mfderiv_eq_fderiv]
      rfl
    _ = mfderiv IK IV J q ((mfderiv IK IK e.symm x) (spUnitCoordinateField v x)) :=
      mfderiv_comp_apply x hJ hC _
    _ = c (q.val * spCayleyTangentOriginalMatrix (show K from v)) := by
      rw [hInv]
      exact spCoordinateReadout_pushes_leftInvariant q v
    _ = _ := by
      rw [spAmbientRightLinear_apply]
      change _ = c ((c).symm (c q.val) * spCayleyTangentOriginalMatrix (show K from v))
      rw [LinearEquiv.symm_apply_apply]

theorem spTrueTangentBracket_in_unit_chart (v w : 𝔤) :
    (show K from (⁅v,w⁆ : 𝔤)) =
      VectorField.lieBracket ℝ (spUnitCoordinateField v) (spUnitCoordinateField w) (0:K) := by
  let e := extChartAt IK (1:G)
  let F : K →L[ℝ] K := mfderiv IK IK e (1:G)
  have hF : F = ContinuousLinearMap.id ℝ K :=
    mfderiv_extChartAt_self (I := IK) (x := (1:G))
  have hU : e.symm ⁻¹' (Set.univ : Set G) ∩ range IK = Set.univ := by
    rw [Set.preimage_univ,Set.univ_inter,ModelWithCorners.range_eq_univ]
  rw [GroupLieAlgebra.bracket_def,← mlieBracketWithin_univ,mlieBracketWithin_apply]
  change F.inverse (lieBracketWithin ℝ (spUnitCoordinateField v) (spUnitCoordinateField w)
      (e.symm ⁻¹' (Set.univ : Set G) ∩ range IK) (e (1:G))) = _
  rw [hF,ContinuousLinearMap.inverse_id,ContinuousLinearMap.id_apply,
    hU,lieBracketWithin_univ,show e (1:G) = 0 from spUnitExtChart_at_one]

/-- The actual manifold tangent bracket, decoded by the derivative, is
the literal quaternion matrix product commutator with its original sign. -/
theorem actualSp_native_tangent_matches_commutator (v w : 𝔤) :
    spCayleyTangentOriginalMatrix (show K from (⁅v,w⁆ : 𝔤)) =
      spCayleyTangentOriginalMatrix (show K from v)*spCayleyTangentOriginalMatrix (show K from w) -
      spCayleyTangentOriginalMatrix (show K from w)*spCayleyTangentOriginalMatrix (show K from v) := by
  let F := spNativeCoordinateInUnitChart (n := n)
  let U := spUnitCoordinateField v
  let W := spUnitCoordinateField w
  let J := (2:ℝ) • (spRealSkewModel n).subtypeL
  let D := spCayleyTangentOriginalMatrix (n := n)
  have hF : ContDiffAt ℝ ∞ F (0:K) := spReadout_unit_chart_smooth
  have hF' : HasFDerivAt F J (0:K) := spReadout_unit_chart_derivative
  have hV : DifferentiableAt ℝ U 0 := spUnitCoordinateField_differentiable v
  have hW : DifferentiableAt ℝ W 0 := spUnitCoordinateField_differentiable w
  have hp (u : 𝔤) :
      (fun x : K => fderiv ℝ F x (spUnitCoordinateField u x)) =ᶠ[𝓝 (0:K)]
        (fun x : K => spAmbientRightLinear (D (show K from u)) (F x)) := by
    have hmem : (extChartAt IK (1:G)).target ∈ 𝓝 (0:K) := by
      rw [← spUnitExtChart_at_one (n := n)]
      exact extChartAt_target_mem_nhds (1:G)
    filter_upwards [hmem] with x hx
    exact spUnitCoordinateField_ambient_relationship u x hx
  have hcalc := VectorField.fderiv_apply_lieBracket (V := U) (W := W) hF
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top) hW hV
  have hV0 : U (0:K) = (show K from v) := spUnitCoordinateField_at_zero v
  have hW0 : W (0:K) = (show K from w) := spUnitCoordinateField_at_zero w
  have hQ (u : 𝔤) :
      fderiv ℝ (fun x : K => spAmbientRightLinear (D (show K from u)) (F x)) 0 =
        (spAmbientRightLinear (D (show K from u))).comp J := by
    exact ((spAmbientRightLinear (D (show K from u))).hasFDerivAt.comp (0:K) hF').fderiv
  change fderiv ℝ F 0 (VectorField.lieBracket ℝ U W 0) =
    fderiv ℝ (fun x : K => fderiv ℝ F x (spUnitCoordinateField w x)) 0 (U 0) -
      fderiv ℝ (fun x : K => fderiv ℝ F x (spUnitCoordinateField v x)) 0 (W 0) at hcalc
  rw [hF'.fderiv,(hp v).fderiv_eq,(hp w).fderiv_eq,hQ v,hQ w,hV0,hW0] at hcalc
  rw [← spTrueTangentBracket_in_unit_chart v w] at hcalc
  have hd (u : K) : (c).symm (J u) = D u := by
    change (c).symm ((2:ℝ) • u.val) = (2:ℝ) • (c).symm u.val
    exact (c).symm.map_smul (2:ℝ) u.val
  have hdec (u a : K) : (c).symm (((spAmbientRightLinear (D a)).comp J) u) =
      D u*D a := by
    rw [ContinuousLinearMap.comp_apply,spAmbientRightLinear_apply,
      LinearEquiv.symm_apply_apply,hd]
  have hc := congrArg (c).symm hcalc
  rw [map_sub,hd,hdec,hdec] at hc
  exact hc

def spRealSkewOriginalLinEquiv : K ≃ₗ[ℝ] ActualSp n where
  toFun x := ⟨(c).symm x.val,(spRealSkew_mem_iff x.val).mp x.prop⟩
  invFun x := ⟨c x.val,⟨x.val,x.prop,rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    exact (c).apply_symm_apply x.val
  right_inv x := by
    apply Subtype.ext
    exact (c).symm_apply_apply x.val
  map_add' x y := by
    apply Subtype.ext
    exact (c).symm.map_add x.val y.val
  map_smul' a x := by
    apply Subtype.ext
    change (c).symm (a • x.val) = a • (c).symm x.val
    exact (c).symm.map_smul a x.val

def spNativeToOriginalSkewLinear : 𝔤 ≃ₗ[ℝ] ActualSp n :=
  (LinearEquiv.smulOfNeZero ℝ K (2:ℝ) (by norm_num)).trans spRealSkewOriginalLinEquiv

private theorem spNativeToOriginalSkewLinear_val (v : 𝔤) :
    (spNativeToOriginalSkewLinear v).val = spCayleyTangentOriginalMatrix (show K from v) := by
  change (c).symm ((2:ℝ) • (show K from v).val) = (2:ℝ) • (c).symm (show K from v).val
  exact (c).symm.map_smul (2:ℝ) (show K from v).val

/-- The Lie equivalence is the original real derivative, decoded from
the literal four coordinates into the actual skew quaternion matrices. -/
def actualSpTangentMatrixLieEquiv : 𝔤 ≃ₗ⁅ℝ⁆ ActualSp n := by
  let e := spNativeToOriginalSkewLinear (n := n)
  refine { toLieHom := { toLinearMap := e.toLinearMap, map_lie' := ?_ }
           invFun := e.symm
           left_inv := e.left_inv
           right_inv := e.right_inv }
  intro v w
  apply Subtype.ext
  change (spNativeToOriginalSkewLinear (⁅v,w⁆ : 𝔤)).val =
    (⁅spNativeToOriginalSkewLinear v,spNativeToOriginalSkewLinear w⁆ : ActualSp n).val
  simpa only [sp_lie_val,spNativeToOriginalSkewLinear_val] using
    actualSp_native_tangent_matches_commutator v w

theorem actualSpTangentMatrixLieEquiv_val (v : 𝔤) :
    (actualSpTangentMatrixLieEquiv v).val = spCayleyTangentOriginalMatrix (show K from v) :=
  spNativeToOriginalSkewLinear_val v

theorem actualSpTangentMatrixLieEquiv_is_inclusion_derivative (v : 𝔤) :
    c (actualSpTangentMatrixLieEquiv v).val =
      mfderiv IK IV (spNativeCoordinateReadout (n := n)) (1:G) v := by
  rw [actualSpTangentMatrixLieEquiv_val, spCayleyTangentOriginalMatrix_coordinate,
    spCoordinateReadout_mfderiv_at_one]
  rfl

#print axioms spUnitCoordinateField_differentiable
#print axioms spUnitCoordinateField_ambient_relationship
#print axioms spTrueTangentBracket_in_unit_chart
#print axioms actualSp_native_tangent_matches_commutator
#print axioms actualSpTangentMatrixLieEquiv
#print axioms actualSpTangentMatrixLieEquiv_is_inclusion_derivative

end
end CannasHarness.Smooth.Ch26CompactSymplectic
