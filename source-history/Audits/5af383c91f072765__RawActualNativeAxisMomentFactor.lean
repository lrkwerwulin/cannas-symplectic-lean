import CannasHarness.Chapter28ActualAxisFactorInvariance

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4800000
noncomputable section
open Set ContinuousAlternatingMap
open scoped ContDiff
namespace CannasHarness.RawActualNativeAxisMomentFactor
open CannasHarness.Chapter28ActualConvexRadialTwoFormData
open CannasHarness.Chapter28ActualAxisMomentFactor

local notation "A₂" => (ℂ [⋀^Fin 2]→L[ℝ]ℝ)
local notation "idC" => ContinuousLinearMap.id ℝ ℂ

def rawActualPlaneArea : A₂ :=
  alternatizeUncurryFin ((ofSubsingletonLIE (𝕜:=ℝ) (E:=ℂ) (F:=ℝ) (0:Fin 1)).toContinuousLinearMap.comp
    (Complex.reCLM.smulRight Complex.imCLM))

theorem rawActualPlaneArea_apply (z v:ℂ) :
    rawActualPlaneArea ![z,v]=z.re*v.im-v.re*z.im := by
  unfold rawActualPlaneArea
  rw [actualRadialAlternatize_one_eval]
  rfl

def rawActualVariableDensity (z:ℂ) : A₂ := (1+Complex.normSq z)•rawActualPlaneArea

def rawActualMoment (z:ℂ) : ℝ := -(Complex.normSq z+(Complex.normSq z)^2/2)

def rawNormSqJet (z:ℂ) : ℂ→L[ℝ]ℝ :=
  (2*z.re)•Complex.reCLM+(2*z.im)•Complex.imCLM

theorem rawNormSq_hasFDerivAt (z:ℂ) :
    HasFDerivAt Complex.normSq (rawNormSqJet z) z := by
  have h := (Complex.reCLM.hasFDerivAt (x:=z)).mul (Complex.reCLM.hasFDerivAt (x:=z))
  have j := (Complex.imCLM.hasFDerivAt (x:=z)).mul (Complex.imCLM.hasFDerivAt (x:=z))
  have he : Complex.normSq=fun x:ℂ↦Complex.reCLM x*Complex.reCLM x+Complex.imCLM x*Complex.imCLM x :=
    funext Complex.normSq_apply
  rw [he]
  apply (h.add j).congr_fderiv
  ext v
  simp only [rawNormSqJet,_root_.add_apply,_root_.smul_apply,
    smul_eq_mul,Complex.reCLM_apply,Complex.imCLM_apply]
  ring

theorem rawMoment_contDiff : ContDiff ℝ ∞ rawActualMoment := by
  have h : ContDiff ℝ ∞ Complex.normSq := by
    rw [show Complex.normSq=(fun x:ℂ↦Complex.reCLM x*Complex.reCLM x+Complex.imCLM x*Complex.imCLM x) from funext Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact (h.add ((h.pow 2).div contDiff_const (fun _↦by norm_num))).neg

theorem rawMu_actual_hamiltonian (z v:ℂ) :
    fderiv ℝ rawActualMoment z v=(rawActualVariableDensity z) ![(2:ℝ)•idC (Complex.I*(idC z)),v] := by
  have h := rawNormSq_hasFDerivAt z
  let Q : ℂ→ℝ := fun q↦-(Complex.normSq q + (1/2:ℝ)*(Complex.normSq q*Complex.normSq q))
  have hQ : rawActualMoment=Q := by funext q; unfold rawActualMoment Q; ring
  have hd := ((h.add ((h.mul h).const_mul (1/2:ℝ))).neg).fderiv
  change fderiv ℝ Q z = _ at hd
  rw [hQ,hd]
  simp only [rawActualVariableDensity,ContinuousAlternatingMap.smul_apply,rawActualPlaneArea_apply,
    ContinuousLinearMap.id_apply,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,zero_sub,zero_add,one_mul,Complex.real_smul,Complex.ofReal_re,Complex.ofReal_im,
    add_zero,sub_zero,rawNormSqJet,Complex.reCLM_apply,Complex.imCLM_apply,_root_.neg_apply,_root_.add_apply,
    _root_.smul_apply,smul_eq_mul]
  ring

/-- A genuinely variable plane form has a nonconstant extracted coefficient;
the proof reads it at 1 from the actual nonconstant native moment law. -/
theorem rawActualAxisNonconstantCoefficient :
    actualAxisMomentCoefficient idC idC 2 rawActualVariableDensity (1:ℂ)=3/2 := by
  have hA : Continuous rawActualVariableDensity := by
    have hC : Continuous Complex.normSq := (Complex.continuous_re.mul Complex.continuous_re).add
      (Complex.continuous_im.mul Complex.continuous_im)
    exact (continuous_const.add hC).smul continuous_const
  have h := actualMoment_eq_signed_axis_factor idC idC (fun _↦rfl) 2 rawActualVariableDensity rawActualMoment
    univ univ isOpen_univ (Subset.rfl) (convex_univ) (mem_univ _) hA.continuousOn
    rawMoment_contDiff.contDiffOn (fun _ _ _ _↦mem_univ _) (fun z _ v↦rawMu_actual_hamiltonian z v)
    (x:=(1:ℂ)) (mem_univ _)
  change rawActualMoment 1=rawActualMoment 0-
    actualAxisMomentCoefficient idC idC 2 rawActualVariableDensity 1*Complex.normSq 1 at h
  norm_num [rawActualMoment] at h
  linarith only [h]

/-- Its actual value at the collapsed axis is 1 and is computed
by the genuine normalized real integral, not an assigned extension. -/
theorem rawActualAxisCollapsedCoefficient :
    actualAxisMomentCoefficient idC idC 2 rawActualVariableDensity (0:ℂ)=1 := by
  rw [actualAxisMomentCoefficient_center]
  norm_num [rawActualVariableDensity,rawActualPlaneArea_apply]

#print axioms rawActualAxisNonconstantCoefficient
#print axioms rawActualAxisCollapsedCoefficient
end CannasHarness.RawActualNativeAxisMomentFactor
