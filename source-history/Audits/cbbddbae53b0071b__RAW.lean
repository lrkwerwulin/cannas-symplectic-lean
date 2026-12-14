import CannasHarness.Chapter26ActualSpIdentityCayleySmooth

/-! Independent statements in the actual quaternion group/array and finite
real coordinates. The literal quaternion equations and denominators below
are not expressed using auxiliary proof certificates. -/
namespace CannasHarness.Smooth.Ch26CompactSymplectic.RAWSpCayley

open Matrix Filter Topology
open scoped Matrix Quaternion ContDiff Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [local instance] quaternionRealCoordTopology quaternionRealCoordT2Space
  quaternion_realCoordTopologicalRing quaternion_realCoordContinuousStar

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
theorem literal_original_coordinates (A : Matrix n n ℍ[ℝ]) (i j : n) :
    spRealCoordinateLin n A i j = ![(A i j).re,(A i j).imI,(A i j).imJ,(A i j).imK] ∧
      spRealCoordinateHomeo n A = spRealCoordinateLin n A :=
  ⟨spRealCoordinateLin_apply A i j,spRealCoordinateHomeo_eq_lin A⟩

theorem literal_true_inverse (A : Matrix n n ℍ[ℝ]) (h : IsUnit A) :
    A * Ring.inverse A = 1 ∧ Ring.inverse A * A = 1 ∧
      ContDiffAt ℝ ∞
        (fun x : n → n → Fin 4 → ℝ =>
          spRealCoordinateLin n (Ring.inverse ((spRealCoordinateLin n).symm x)))
        (spRealCoordinateLin n A) := by
  refine ⟨Ring.mul_inverse_cancel A h,Ring.inverse_mul_cancel A h,?_⟩
  exact spRealCoordinateInv_smoothAt _ (by rwa [LinearEquiv.symm_apply_apply])

theorem literal_actual_quaternion_adjoint (A : Matrix n n ℍ[ℝ])
    (h : IsUnit (1-A)) (hs : Aᴴ = -A) :
    let Q := (1+A) * Ring.inverse (1-A)
    Qᴴ*Q = 1 ∧ Q*Qᴴ = 1 :=
  (actualSp_realCoord_group_mem_iff _).mp (spCayleyPlus_mem_unitary A h hs)

theorem literal_open_maps_both_denominators :
    (actualSpIdentityCayleyChart n).source =
      {Q : unitary (Matrix n n ℍ[ℝ]) | IsUnit (Q.val+1)} ∧
    (actualSpIdentityCayleyChart n).target =
      {x : spRealSkewModel n | IsUnit (1-(spRealCoordinateLin n).symm x.val)} ∧
    IsOpen (actualSpIdentityCayleyChart n).source ∧ IsOpen (actualSpIdentityCayleyChart n).target :=
  ⟨rfl,rfl,(actualSpIdentityCayleyChart n).open_source,(actualSpIdentityCayleyChart n).open_target⟩

theorem literal_from_original_group (Q : unitary (Matrix n n ℍ[ℝ])) (h : IsUnit (Q.val+1)) :
    (actualSpIdentityCayleyChart n Q).val =
      spRealCoordinateLin n ((Q.val-1) * Ring.inverse (Q.val+1)) ∧
    ((Q.val-1) * Ring.inverse (Q.val+1))ᴴ = -((Q.val-1) * Ring.inverse (Q.val+1)) ∧
    (actualSpIdentityCayleyChart n).symm (actualSpIdentityCayleyChart n Q) = Q :=
  ⟨spRealCayleyToSkew_val Q h,spCayleyMinus_is_skew Q.val h Q.prop,
    (actualSpIdentityCayleyChart n).left_inv h⟩

theorem literal_from_actual_skew (x : spRealSkewModel n)
    (h : IsUnit (1-(spRealCoordinateLin n).symm x.val)) :
    let A := (spRealCoordinateLin n).symm x.val
    ((actualSpIdentityCayleyChart n).symm x).val = (1+A) * Ring.inverse (1-A) ∧
    actualSpIdentityCayleyChart n ((actualSpIdentityCayleyChart n).symm x) = x ∧
    ContDiffAt ℝ ∞ (fun y : spRealSkewModel n =>
      spRealCoordinateLin n ((actualSpIdentityCayleyChart n).symm y).val) x :=
  ⟨spRealCayleyFromSkew_val x h,(actualSpIdentityCayleyChart n).right_inv h,
    actualSpCayleyParametrization_smoothAt x h⟩

theorem literal_actual_forward_smooth_corestriction (Q : unitary (Matrix n n ℍ[ℝ]))
    (h : IsUnit (Q.val+1)) :
    let q := spRealCoordinateLin n Q.val
    ContDiffAt ℝ ∞ (spRealCayleyMinusExtension (n := n)) q ∧
    spRealCayleyMinusExtension q = actualSpIdentityCayleyChart n Q :=
  ⟨spRealCayleyMinusExtension_smoothAt _ (by rwa [LinearEquiv.symm_apply_apply]),
    (actualSpIdentityCayleyChart_eq_extension Q h).symm⟩

theorem literal_identity_and_zero :
    (1 : unitary (Matrix n n ℍ[ℝ])) ∈ (actualSpIdentityCayleyChart n).source ∧
    actualSpIdentityCayleyChart n 1 = 0 ∧
    (0 : spRealSkewModel n) ∈ (actualSpIdentityCayleyChart n).target ∧
    (actualSpIdentityCayleyChart n).symm 0 = 1 :=
  ⟨(actualSpIdentityCayleyChart_at_one (n := n)).1,(actualSpIdentityCayleyChart_at_one (n := n)).2,
    (actualSpIdentityCayleyChart_at_zero (n := n)).1,(actualSpIdentityCayleyChart_at_zero (n := n)).2⟩

#print axioms literal_original_coordinates
#print axioms literal_true_inverse
#print axioms literal_actual_quaternion_adjoint
#print axioms literal_open_maps_both_denominators
#print axioms literal_from_original_group
#print axioms literal_from_actual_skew
#print axioms literal_actual_forward_smooth_corestriction
#print axioms literal_identity_and_zero

end
end CannasHarness.Smooth.Ch26CompactSymplectic.RAWSpCayley
