import CannasHarness.Chapter26ActualSOIdentityCayleyChart
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-! On their actual invertible domains, both ambient matrix formulas
are smooth. In particular the true local parametrization of SO in the
matrix ambient space is smooth with derivative twice skew inclusion. -/

namespace CannasHarness.Smooth.Ch26Orthogonal

open Matrix Set Filter
open scoped Matrix.Norms.Operator ContDiff RightActions
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℝ

private theorem actual_matrix_inv_smooth (A : Mat) (h : IsUnit A.det) :
    ContDiffAt ℝ ∞ (Inv.inv : Mat → Mat) A := by
  rw [show (Inv.inv : Mat → Mat) = Ring.inverse from funext Matrix.nonsing_inv_eq_ringInverse]
  exact contDiffAt_ringInverse ℝ (Matrix.nonsingInvUnit A h)

theorem cayleyPlus_ambient_smooth (A : Mat) (h : IsUnit (1-A).det) :
    ContDiffAt ℝ ∞ cayleyPlus A := by
  have hp : ContDiffAt ℝ ∞ (fun p : Mat => 1+p) A := contDiffAt_const.add contDiffAt_id
  have hm : ContDiffAt ℝ ∞ (fun p : Mat => 1-p) A := contDiffAt_const.sub contDiffAt_id
  exact hp.mul ((actual_matrix_inv_smooth (1-A) h).comp (f := fun p : Mat => 1-p) A hm)

theorem cayleyMinus_ambient_smooth (Q : Mat) (h : IsUnit (Q+1).det) :
    ContDiffAt ℝ ∞ cayleyMinus Q := by
  have hp : ContDiffAt ℝ ∞ (fun p : Mat => p+1) Q := contDiffAt_id.add contDiffAt_const
  have hm : ContDiffAt ℝ ∞ (fun p : Mat => p-1) Q := contDiffAt_id.sub contDiffAt_const
  exact hm.mul ((actual_matrix_inv_smooth (Q+1) h).comp (f := fun p : Mat => p+1) Q hp)

theorem actualSO_cayley_parametrization_smooth (A : ActualSkew n) (hA : A ∈ soCayleySkewPatch n) :
    ContDiffAt ℝ ∞ (fun B : ActualSkew n => ((actualSOIdentityCayleyChart n).symm B).val) A := by
  have hA' : IsUnit (1-A.val).det := hA
  have h : ContDiffAt ℝ ∞ (fun B : ActualSkew n => cayleyPlus B.val) A :=
    (cayleyPlus_ambient_smooth A.val hA').comp (f := fun B : ActualSkew n => B.val) A
      (actualSkewMatrices n).subtypeL.contDiff.contDiffAt
  apply h.congr_of_eventuallyEq
  filter_upwards [soCayleySkewPatch_open.mem_nhds hA] with B hB
  exact soCayleyFromSkew_val B hB

private theorem cayleyPlus_add_form (A : Mat) (h : IsUnit (1-A).det) :
    cayleyPlus A = 1 + (A+A)*(1-A)⁻¹ := by
  rw [cayleyPlus, show 1+A = (1-A)+(A+A) by noncomm_ring,add_mul,Matrix.mul_nonsing_inv _ h]

set_option backward.isDefEq.respectTransparency false in
theorem cayleyPlus_fderiv_zero :
    HasFDerivAt (cayleyPlus (n := n)) ((2:ℝ) • ContinuousLinearMap.id ℝ Mat) (0:Mat) := by
  let g : Mat → Mat := fun z => (1-z)⁻¹
  have h0 : IsUnit ((1:Mat)-0).det := by simp
  have hg' : ContDiffAt ℝ ∞ g 0 :=
    (actual_matrix_inv_smooth (1-(0:Mat)) h0).comp (f := fun p : Mat => 1-p) 0 (contDiffAt_const.sub contDiffAt_id)
  have hg : DifferentiableAt ℝ g 0 := hg'.differentiableAt (by simp)
  have hg0 : g 0 = 1 := by simp [g]
  have hA : HasFDerivAt (fun A : Mat => A+A)
      (ContinuousLinearMap.id ℝ Mat + ContinuousLinearMap.id ℝ Mat) 0 :=
    (hasFDerivAt_id 0).add (hasFDerivAt_id 0)
  have hp := (hA.mul' hg.hasFDerivAt).const_add (1:Mat)
  have hlin : ((0:Mat)+(0:Mat)) • fderiv ℝ g 0 +
      ((ContinuousLinearMap.id ℝ Mat + ContinuousLinearMap.id ℝ Mat) <• g 0) =
        (2:ℝ) • ContinuousLinearMap.id ℝ Mat := by
    apply ContinuousLinearMap.ext
    intro v
    simp [hg0,two_smul]
  have he : HasFDerivAt (fun A : Mat => 1+(A+A)*g A)
      ((2:ℝ) • ContinuousLinearMap.id ℝ Mat) 0 := by
    change HasFDerivAt (fun A : Mat => 1+(A+A)*g A)
      (((0:Mat)+(0:Mat)) • fderiv ℝ g 0 +
        ((ContinuousLinearMap.id ℝ Mat + ContinuousLinearMap.id ℝ Mat) <• g 0)) 0 at hp
    rwa [hlin] at hp
  apply he.congr_of_eventuallyEq
  have hc : Continuous (fun A : Mat => 1-A) := continuous_const.sub continuous_id
  have ho : IsOpen {A : Mat | IsUnit (1-A).det} := by
    simpa only [isUnit_iff_ne_zero] using isOpen_ne_fun hc.matrix_det continuous_const
  filter_upwards [ho.mem_nhds h0] with A hA
  exact cayleyPlus_add_form A hA

set_option backward.isDefEq.respectTransparency false in
theorem actualSO_cayley_parametrization_at_zero :
    HasFDerivAt (fun B : ActualSkew n => ((actualSOIdentityCayleyChart n).symm B).val)
      ((2:ℝ) • (actualSkewMatrices n).subtypeL) (0 : ActualSkew n) := by
  have h0 : (0 : ActualSkew n) ∈ soCayleySkewPatch n := soCayley_zero_mem
  have hg : HasFDerivAt (fun B : ActualSkew n => cayleyPlus B.val)
      ((2:ℝ) • (actualSkewMatrices n).subtypeL) 0 := by
    let incl : ActualSkew n →L[ℝ] Mat := (actualSkewMatrices n).subtypeL
    have hout : HasFDerivAt (cayleyPlus (n := n))
        ((2:ℝ) • ContinuousLinearMap.id ℝ Mat) (incl (0 : ActualSkew n)) := by
      simpa only [map_zero] using cayleyPlus_fderiv_zero (n := n)
    have he := HasFDerivAt.comp (f := fun B : ActualSkew n => incl B)
      (g := cayleyPlus (n := n)) (0 : ActualSkew n) hout incl.hasFDerivAt
    change HasFDerivAt (fun B : ActualSkew n => cayleyPlus B.val)
      (((2:ℝ) • ContinuousLinearMap.id ℝ Mat).comp (actualSkewMatrices n).subtypeL) 0 at he
    rwa [ContinuousLinearMap.smul_comp,ContinuousLinearMap.id_comp] at he
  apply hg.congr_of_eventuallyEq
  filter_upwards [soCayleySkewPatch_open.mem_nhds h0] with B hB
  exact soCayleyFromSkew_val B hB

#print axioms cayleyPlus_ambient_smooth
#print axioms cayleyMinus_ambient_smooth
#print axioms actualSO_cayley_parametrization_smooth
#print axioms actualSO_cayley_parametrization_at_zero

end
end CannasHarness.Smooth.Ch26Orthogonal
