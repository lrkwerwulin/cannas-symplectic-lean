import CannasHarness.Chapter29AffineKernelMomentZero
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Canonical continuous-dual realization of the unchanged literal nu,
its exact native Frechet differential and full smoothness. No regular
value or derivative-surjectivity witness is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped ContDiff
namespace CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29AffineKernelMomentZero
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) (s : Finset I)

-- Pin the existing canonical operator-norm instances to avoid the
-- nested continuous-dual algebra/topology diamond; no new norm is chosen.
local instance actualKernelDualNorm :
    NormedAddCommGroup ((actualOriginalRealNormalMap Gamma normal s).ker→L[ℝ]ℝ) := inferInstance
local instance actualKernelDualNormedSpace :
    NormedSpace ℝ ((actualOriginalRealNormalMap Gamma normal s).ker→L[ℝ]ℝ) := inferInstance

/-- Canonical normed realization, with EXACT same underlying literal
nu: no ad-hoc norm/topology is imposed on an algebraic dual. -/
def actualContinuousKernelMoment (z : s→ℂ) :
    (actualOriginalRealNormalMap Gamma normal s).ker→L[ℝ]ℝ :=
  (actualRestrictedKernelMoment Gamma normal bounds s z).toContinuousLinearMap

theorem actualContinuousKernelMoment_value (z : s→ℂ)
    (v : (actualOriginalRealNormalMap Gamma normal s).ker) :
    actualContinuousKernelMoment Gamma normal bounds s z v=
      actualRestrictedKernelMoment Gamma normal bounds s z v := rfl

theorem actualContinuousKernelMoment_zero_iff (z : s→ℂ) :
    actualContinuousKernelMoment Gamma normal bounds s z=0 ↔
      actualRestrictedKernelMoment Gamma normal bounds s z=0 := by
  constructor <;> intro h <;> ext v
  · exact congrArg (fun f : (actualOriginalRealNormalMap Gamma normal s).ker→L[ℝ]ℝ ↦ f v) h
  · exact congrArg (fun f : Module.Dual ℝ (actualOriginalRealNormalMap Gamma normal s).ker ↦ f v) h

def actualKernelCoordinate (i : s) : (actualOriginalRealNormalMap Gamma normal s).ker→L[ℝ]ℝ :=
  (ContinuousLinearMap.proj i).comp (actualOriginalRealNormalMap Gamma normal s).ker.subtypeL

def actualScalarMomentDifferential (z : s→ℂ) (i : s) : (s→ℂ)→L[ℝ]ℝ :=
  (-Complex.re (z i))•(Complex.reCLM.comp (ContinuousLinearMap.proj i))+
    (-Complex.im (z i))•(Complex.imCLM.comp (ContinuousLinearMap.proj i))

def actualKernelMomentDifferential (z : s→ℂ) :
    (s→ℂ)→L[ℝ]((actualOriginalRealNormalMap Gamma normal s).ker→L[ℝ]ℝ) :=
  ∑i,(actualScalarMomentDifferential s z i).smulRight (actualKernelCoordinate Gamma normal s i)

theorem actualContinuousKernelMoment_sum (z : s→ℂ) :
    actualContinuousKernelMoment Gamma normal bounds s z=
      ∑i,(bounds i.val-Complex.normSq (z i)/2)•actualKernelCoordinate Gamma normal s i := by
  ext v
  change (∑i,v.val i*(bounds i.val-Complex.normSq (z i)/2))=_
  simp [actualKernelCoordinate,mul_comm]

theorem actualScalarMoment_hasFDerivAt (z : s→ℂ) (i : s) :
    HasFDerivAt (fun w : s→ℂ ↦ bounds i.val-Complex.normSq (w i)/2)
      (actualScalarMomentDifferential s z i) z := by
  have hr := Complex.reCLM.hasFDerivAt.comp z
    (ContinuousLinearMap.proj i : (s→ℂ)→L[ℝ]ℂ).hasFDerivAt
  have hi := Complex.imCLM.hasFDerivAt.comp z
    (ContinuousLinearMap.proj i : (s→ℂ)→L[ℝ]ℂ).hasFDerivAt
  have h := (((hr.mul hr).add (hi.mul hi)).const_smul (1/2 : ℝ)).const_sub (bounds i.val)
  convert! h using 1
  · funext w
    simp only [Complex.normSq_apply,Pi.smul_apply,Pi.add_apply,Pi.mul_apply,
      Function.comp_apply,ContinuousLinearMap.proj_apply,Complex.reCLM_apply,Complex.imCLM_apply,smul_eq_mul]
    ring
  · ext w
    simp [actualScalarMomentDifferential]
    ring

/-- Actual native Frechet derivative of the ORIGINAL nu, expressed in
its canonical continuous-dual realization. -/
theorem actualKernelMoment_hasFDerivAt (z : s→ℂ) :
    HasFDerivAt (actualContinuousKernelMoment Gamma normal bounds s)
      (actualKernelMomentDifferential Gamma normal s z) z := by
  have h := HasFDerivAt.sum (u := Finset.univ) (fun i _ ↦
    (actualScalarMoment_hasFDerivAt bounds s z i).smul_const (actualKernelCoordinate Gamma normal s i))
  convert! h using 1
  funext w
  rw [actualContinuousKernelMoment_sum]
  simp only [Finset.sum_apply]

/-- Full scalar evaluation, including the signed 1/2 cancellation. -/
theorem actualKernelMomentDifferential_value (z w : s→ℂ)
    (v : (actualOriginalRealNormalMap Gamma normal s).ker) :
    actualKernelMomentDifferential Gamma normal s z w v=
      -∑i,v.val i*((z i).re*(w i).re+(z i).im*(w i).im) := by
  simp only [actualKernelMomentDifferential,sum_apply,
    ContinuousLinearMap.smulRight_apply,actualScalarMomentDifferential,
    add_apply,smul_apply,ContinuousLinearMap.comp_apply,Complex.reCLM_apply,
    Complex.imCLM_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,
    actualKernelCoordinate,Submodule.coe_subtypeL]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change ((-(z i).re)*(w i).re+(-(z i).im)*(w i).im)*v.val i=
    -(v.val i*((z i).re*(w i).re+(z i).im*(w i).im))
  ring

theorem actualKernelMoment_fderiv (z : s→ℂ) :
    fderiv ℝ (actualContinuousKernelMoment Gamma normal bounds s) z=
      actualKernelMomentDifferential Gamma normal s z :=
  (actualKernelMoment_hasFDerivAt Gamma normal bounds s z).fderiv

/-- The actual map is polynomial-smooth on all complex coordinates. -/
theorem actualKernelMoment_contDiff :
    ContDiff ℝ ∞ (actualContinuousKernelMoment Gamma normal bounds s) := by
  have hScalar (i : s) : ContDiff ℝ ∞ (fun z : s→ℂ ↦ bounds i.val-Complex.normSq (z i)/2) := by
    have hr : ContDiff ℝ ∞ (fun z : s→ℂ ↦ (z i).re) := Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ i)
    have hi : ContDiff ℝ ∞ (fun z : s→ℂ ↦ (z i).im) := Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ i)
    have h := ((hr.mul hr).add (hi.mul hi)).mul (contDiff_const (c := (1/2 : ℝ)))
    have hh := (contDiff_const (c := bounds i.val)).sub h
    convert! hh using 1
    funext z
    rw [Complex.normSq_apply]
    ring
  have h := ContDiff.sum (fun i (_ : i∈Finset.univ) ↦
    (hScalar i).smul (contDiff_const (c := actualKernelCoordinate Gamma normal s i)))
  convert! h using 1
  funext z
  exact actualContinuousKernelMoment_sum Gamma normal bounds s z

end CannasHarness.Chapter29NativeKernelMomentDerivative
