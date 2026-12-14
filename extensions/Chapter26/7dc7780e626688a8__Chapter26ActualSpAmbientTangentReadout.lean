import CannasHarness.Chapter26ActualSpCayleyDerivative
import CannasHarness.Chapter26ActualSpNativeLieGroup
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! The genuine manifold readout derivative and the pushforward of the
actual Mathlib left-invariant fields into four real quaternion coordinates. -/

namespace CannasHarness.Smooth.Ch26CompactSymplectic

open Set Function Filter Matrix IsManifold Topology
open scoped Matrix Quaternion ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [local instance] quaternionRealCoordTopology quaternionRealCoordT2Space
  quaternion_realCoordTopologicalRing quaternion_realCoordContinuousStar
  actualSpTranslatedCayleyAtlas actualSpTranslatedCayleyManifold actualSp_native_lieGroup

variable {n : Type*} [Fintype n]
local notation "Mat" => Matrix n n ℍ[ℝ]
local notation "K" => (spRealSkewModel n)
local notation "V" => SpRealMatrixCoordinates n
local notation "c" => spRealCoordinateLin n
local notation "IK" => 𝓘(ℝ,K)
local notation "IV" => 𝓘(ℝ,V)

theorem actualSpSkewCoordinateComplete : CompleteSpace K := by
  apply IsComplete.completeSpace_coe
  exact (spRealSkewModel_closed (n := n)).isComplete

variable [DecidableEq n]
local notation "G" => unitary Mat
local notation "𝔤" => GroupLieAlgebra IK G

def spNativeCoordinateReadout (g : G) : V := c g.val

def spNativeCoordinateInUnitChart (x : K) : V :=
  spNativeCoordinateReadout ((extChartAt IK (1:G)).symm x)

theorem spUnitExtChart_at_one : extChartAt IK (1:G) (1:G) = 0 :=
  (spTranslatedCayleyChart_center (1:G)).2

theorem spUnitExtChart_target :
    (extChartAt IK (1:G)).target = (actualSpIdentityCayleyChart n).target := by
  rw [extChartAt_target]
  change id ⁻¹' (spTranslatedCayleyChart (1:G)).target ∩ Set.range id = _
  rw [Set.preimage_id,Set.range_id,Set.inter_univ,spTranslatedCayleyChart_target]

theorem spUnitCoordinateReadout_eq_native_inverse :
    spNativeCoordinateInUnitChart (n := n) =
      (fun x : K => c ((actualSpIdentityCayleyChart n).symm x).val) := by
  funext x
  change c ((spTranslatedCayleyChart (1:G)).symm x).val = _
  rw [spTranslatedCayleyChart_symm_apply,one_mul]

theorem spReadout_unit_chart_smooth :
    ContDiffAt ℝ ∞ (spNativeCoordinateInUnitChart (n := n)) (0:K) := by
  rw [spUnitCoordinateReadout_eq_native_inverse]
  exact actualSpCayleyParametrization_smoothAt 0 (actualSpIdentityCayleyChart_at_zero (n := n)).1

theorem spReadout_unit_chart_derivative :
    HasFDerivAt (spNativeCoordinateInUnitChart (n := n))
      ((2:ℝ) • (spRealSkewModel n).subtypeL) (0:K) := by
  rw [spUnitCoordinateReadout_eq_native_inverse]
  exact actualSpIdentityCayleyParametrization_fderiv_at_zero

theorem spCoordinateReadout_mfderiv_at_one :
    mfderiv IK IV (spNativeCoordinateReadout (n := n)) (1:G) =
      (2:ℝ) • (spRealSkewModel n).subtypeL := by
  have hd : MDifferentiableAt IK IV (spNativeCoordinateReadout (n := n)) (1:G) :=
    (actualSp_coordinate_readout_smooth (n := n) (1:G)).mdifferentiableAt (by simp)
  rw [hd.mfderiv,ModelWithCorners.range_eq_univ,fderivWithin_univ,spUnitExtChart_at_one]
  have he : writtenInExtChartAt IK IV (1:G) (spNativeCoordinateReadout (n := n)) =
      spNativeCoordinateInUnitChart (n := n) := by
    funext x
    simp [writtenInExtChartAt,spNativeCoordinateInUnitChart]
  rw [he]
  exact spReadout_unit_chart_derivative.fderiv

/-- The actual right quaternion matrix multiplication after real readout.
It is continuous real linear by the already checked bilinear action. -/
def spAmbientRightLinear (A : Mat) : V →L[ℝ] V := spRealLeftCoordinateCLM.flip (c A)

theorem spAmbientRightLinear_apply (A : Mat) (x : V) :
    spAmbientRightLinear A x = c ((c).symm x * A) := by
  change spRealLeftCoordinateCLM x (c A) = _
  rw [spRealLeftCoordinateCLM_apply,spRealLeftRep_apply]

/-- Decode the actually computed differential into the original tangent
matrices, not into a substitute Lie algebra. -/
def spCayleyTangentOriginalMatrix (v : K) : Mat := (2:ℝ) • (c).symm v.val

omit [Fintype n] [DecidableEq n] in
theorem spCayleyTangentOriginalMatrix_coordinate (v : K) :
    c (spCayleyTangentOriginalMatrix v) = (2:ℝ) • v.val := by
  rw [spCayleyTangentOriginalMatrix,map_smul,LinearEquiv.apply_symm_apply]

omit [Fintype n] [DecidableEq n] in
theorem spCayleyTangentOriginalMatrix_skew (v : K) :
    spCayleyTangentOriginalMatrix v ∈ spSubmodule n :=
  (spSubmodule n).smul_mem 2 ((spRealSkew_mem_iff v.val).mp v.prop)

/-- Under the literal derivative, the original left-invariant field is
the ambient original matrix product g times the decoded tangent. -/
theorem spCoordinateReadout_pushes_leftInvariant (g : G) (v : 𝔤) :
    mfderiv IK IV (spNativeCoordinateReadout (n := n)) g (mulInvariantVectorField v g) =
      c (g.val * spCayleyTangentOriginalMatrix (show K from v)) := by
  let J := spNativeCoordinateReadout (n := n)
  let L : G → G := (g * ·)
  let ℒ : V →L[ℝ] V := spRealLeftCLM g.val
  have hJ (q : G) : MDifferentiableAt IK IV J q :=
    (actualSp_coordinate_readout_smooth (n := n) q).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt IK IK L (1:G) :=
    (contMDiff_mul_left (I := IK) (n := ∞) (a := g)).contMDiffAt.mdifferentiableAt (by simp)
  have hℒ : MDifferentiableAt IV IV ℒ (J (1:G)) :=
    ℒ.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have hℒ' : mfderiv IV IV ℒ (J (1:G)) = ℒ :=
    ℒ.hasFDerivAt.hasMFDerivAt.mfderiv
  have heL : L (1:G) = g := mul_one g
  have he : J ∘ L = ℒ ∘ J := by
    funext q
    change c (g.val*q.val) = spRealLeftCLM g.val (c q.val)
    rw [spRealLeftCLM_apply,LinearEquiv.symm_apply_apply]
  calc
    _ = mfderiv IK IV (J ∘ L) (1:G) v :=
      (mfderiv_comp_apply_of_eq (1:G) (hJ g) hL heL v).symm
    _ = mfderiv IK IV (ℒ ∘ J) (1:G) v := by rw [he]
    _ = mfderiv IV IV ℒ (J (1:G)) (mfderiv IK IV J (1:G) v) :=
      mfderiv_comp_apply _ hℒ (hJ (1:G)) v
    _ = _ := by
      rw [hℒ',show mfderiv IK IV J (1:G) = _ from spCoordinateReadout_mfderiv_at_one]
      change spRealLeftCLM g.val ((2:ℝ) • (show K from v).val) = _
      rw [← spCayleyTangentOriginalMatrix_coordinate (show K from v),
        spRealLeftCLM_apply,LinearEquiv.symm_apply_apply]

#print axioms actualSpSkewCoordinateComplete
#print axioms spReadout_unit_chart_derivative
#print axioms spCoordinateReadout_mfderiv_at_one
#print axioms spCayleyTangentOriginalMatrix_skew
#print axioms spCoordinateReadout_pushes_leftInvariant

end
end CannasHarness.Smooth.Ch26CompactSymplectic
