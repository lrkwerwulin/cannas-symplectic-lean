import CannasHarness.Chapter26ActualSpIdentityCayleySmooth
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Derive the actual inverse Cayley differential at zero.
Work on the previously verified real coordinates, multiplying genuine
quaternion matrices only via the exact continuous real bilinear map. -/

namespace CannasHarness.Smooth.Ch26CompactSymplectic

open Matrix Filter Topology Set
open scoped Matrix Quaternion Ring ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [local instance] quaternionRealCoordTopology quaternionRealCoordT2Space
  quaternion_realCoordTopologicalRing quaternion_realCoordContinuousStar

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℍ[ℝ]
local notation "V" => SpRealMatrixCoordinates n
local notation "K" => (spRealSkewModel n)
local notation "c" => spRealCoordinateLin n

private theorem spCayleyPlus_add_form (A : Mat) (h : IsUnit (1-A)) :
    spCayleyPlus A = 1 + (A+A)*(1-A)⁻¹ʳ := by
  rw [spCayleyPlus,show 1+A = (1-A)+(A+A) by abel,Matrix.add_mul,
    Ring.mul_inverse_cancel _ h]

/-- The factor two follows from the actual Cayley formula, the smooth
inverse operation on its unit locus, and the genuine real bilinear
matrix multiplication; it is not supplied as a normalization. -/
theorem spCayleyPlus_real_fderiv_at_zero :
    HasFDerivAt (spCayleyPlus_real (n := n)) ((2:ℝ) • ContinuousLinearMap.id ℝ V) (0:V) := by
  let η : V := c (1:Mat)
  let u : V → V := fun x => spRealCoordinateInv (η-x)
  let L : V →L[ℝ] (V →L[ℝ] V) := spRealLeftCoordinateCLM
  let T : V →L[ℝ] (V →L[ℝ] V) := L+L
  have hη : IsUnit ((c).symm (η-(0:V))) := by
    simp [η]
  have hsub : ContDiffAt ℝ ∞ (fun x : V => η-x) 0 := contDiffAt_const.sub contDiffAt_id
  have hud : DifferentiableAt ℝ u 0 :=
    ((spRealCoordinateInv_smoothAt (η-0) hη).comp (0:V) hsub).differentiableAt (by simp)
  have hu (x : V) : u x = c ((1-(c).symm x)⁻¹ʳ) := by
    unfold u spRealCoordinateInv η
    rw [map_sub,LinearEquiv.symm_apply_apply]
  have hzero : u 0 = η := by rw [hu,map_zero,sub_zero,Ring.inverse_one]
  have hT (x : V) : T x (u x) = c (((c).symm x + (c).symm x) * (1-(c).symm x)⁻¹ʳ) := by
    calc
      _ = L (x+x) (u x) := by rw [map_add]; rfl
      _ = _ := by
        change spRealLeftCoordinateCLM (x+x) (u x) = _
        rw [hu,spRealLeftCoordinateCLM_apply,spRealLeftRep_apply,map_add]
  have hEval (x : V) : T x η = x+x := by
    calc
      _ = L (x+x) η := by rw [map_add]; rfl
      _ = _ := by
        change spRealLeftCoordinateCLM (x+x) (c (1:Mat)) = _
        rw [spRealLeftCoordinateCLM_apply,spRealLeftRep_apply,mul_one,LinearEquiv.apply_symm_apply]
  have hD : (T 0).comp (fderiv ℝ u 0) + T.flip (u 0) =
      (2:ℝ) • ContinuousLinearMap.id ℝ V := by
    apply ContinuousLinearMap.ext
    intro x
    rw [_root_.add_apply,ContinuousLinearMap.comp_apply,map_zero,
      _root_.zero_apply,zero_add,ContinuousLinearMap.flip_apply,hzero,hEval]
    simp only [two_smul,_root_.add_apply,ContinuousLinearMap.id_apply]
  have hloc : HasFDerivAt (fun x : V => η+T x (u x))
      ((T 0).comp (fderiv ℝ u 0) + T.flip (u 0)) (0:V) :=
    (T.hasFDerivAt.clm_apply hud.hasFDerivAt).const_add η
  rw [hD] at hloc
  have hopen : IsOpen {x : V | IsUnit (1-(c).symm x)} :=
    spRealUnitLocus_open.preimage (continuous_const.sub (spRealCoordinateHomeo n).symm.continuous)
  have hin : (0:V) ∈ {x : V | IsUnit (1-(c).symm x)} := by
    change IsUnit (1-(c).symm (0:V))
    simp
  apply hloc.congr_of_eventuallyEq
  filter_upwards [hopen.mem_nhds hin] with x hx
  change c (spCayleyPlus ((c).symm x)) = η+T x (u x)
  rw [spCayleyPlus_add_form _ hx,map_add,hT]

theorem actualSpIdentityCayleyParametrization_fderiv_at_zero :
    HasFDerivAt (fun x : K => c ((actualSpIdentityCayleyChart n).symm x).val)
      ((2:ℝ) • (spRealSkewModel n).subtypeL) (0:K) := by
  let L : K →L[ℝ] V := (spRealSkewModel n).subtypeL
  have ho : HasFDerivAt (spCayleyPlus_real (n := n))
      ((2:ℝ) • ContinuousLinearMap.id ℝ V) (L (0:K)) :=
    spCayleyPlus_real_fderiv_at_zero
  have hi := ho.comp (0:K) L.hasFDerivAt
  rw [ContinuousLinearMap.smul_comp,ContinuousLinearMap.id_comp] at hi
  have hzero := (actualSpIdentityCayleyChart_at_zero (n := n)).1
  apply hi.congr_of_eventuallyEq
  filter_upwards [(actualSpIdentityCayleyChart n).open_target.mem_nhds hzero] with x hx
  change c (spRealCayleyFromSkew x).val = spCayleyPlus_real x.val
  rw [spRealCayleyFromSkew_val x hx,spCayleyPlus_real]

#print axioms spCayleyPlus_real_fderiv_at_zero
#print axioms actualSpIdentityCayleyParametrization_fderiv_at_zero

end
end CannasHarness.Smooth.Ch26CompactSymplectic
