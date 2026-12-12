import CannasHarness.Chapter28ActualMarkedOriginalCharacterFrame
import CannasHarness.Chapter28ActualStockCharacterIntegerMatrix
import CannasHarness.Chapter28ActualFaithfulIntegerTorusLattice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module BigOperators
open LinearMap (BilinForm)
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.MarkedCharacterLatticeRAW
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter28ActualMarkedOriginalCharacterFrame
open CannasHarness.Chapter28ActualMatchedComplexSliceReindex
open CannasHarness.Chapter28ActualPeriodicCharacterIntegralRate
open CannasHarness.Chapter28ActualFaithfulIntegerTorusLattice

def rot : Circle→*(ℂ≃L[ℝ]ℂ) := ContinuousLinearEquiv.smulLeft
theorem hc : Continuous (fun g : Circle↦(rot g).toContinuousLinearMap) :=
  (ContinuousLinearMap.mul ℝ ℂ).continuous.comp continuous_subtype_val
local instance rawCircleDim : Fact (finrank ℝ ℂ=1+1) := finrank_real_complex_fact'
theorem hS : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ→L[ℝ]ℂ) ∞
    (fun g : Circle↦(rot g).toContinuousLinearMap) :=
  (ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp (fun x↦contMDiff_coe_sphere (m:=∞) (n:=1) x)

def area : BilinForm ℝ ℂ :=
  LinearMap.mk₂ ℝ (fun x y : ℂ↦x.re*y.im-x.im*y.re)
    (fun x y z↦by simp only [Complex.add_re,Complex.add_im];ring)
    (fun r x y↦by simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul];ring)
    (fun x y z↦by simp only [Complex.add_re,Complex.add_im];ring)
    (fun r x y↦by simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul];ring)

theorem area_apply (x y : ℂ) : area x y=x.re*y.im-x.im*y.re := rfl
theorem ha : area.IsAlt := fun x↦by rw [area_apply];ring
theorem hn : area.Nondegenerate := by
  constructor
  · intro x h
    apply Complex.ext
    · simpa [area_apply] using h Complex.I
    · simpa [area_apply] using h 1
  · intro x h
    apply Complex.ext
    · simpa [area_apply] using h Complex.I
    · simpa [area_apply] using h 1
theorem hB (g : Circle) (u v : ℂ) : area (rot g u) (rot g v)=area u v := by
  change area ((g:ℂ)*u) ((g:ℂ)*v)=area u v
  calc
    _=Complex.normSq (g:ℂ)*area u v := by
      simp only [area_apply,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
      ring
    _=_ := by rw [Circle.normSq_coe,one_mul]

/-- Actual rotation, actual common orthonormal character frame,
and literal original positive area, tested together. -/
theorem raw_original_character_frame_area :
    actualStandardSlicePair
      (actualMarkedOriginalCharacterFrame rot hc area ha hn hB hS (1:ℂ))
      (actualMarkedOriginalCharacterFrame rot hc area ha hn hB hS Complex.I)=1 := by
  rw [actualMarkedOriginalCharacterFrame_form,area_apply]
  simp

def reverseCircle (t : ℝ) : Circle := Circle.exp (-2*Real.pi*t)
theorem reverseCircle_mul (t s : ℝ) : reverseCircle (t+s)=reverseCircle t*reverseCircle s := by
  simp [reverseCircle,mul_add,Circle.exp_add]
theorem reverseCircle_jet : HasDerivAt (fun t : ℝ↦(reverseCircle t:ℂ))
    (((-2*Real.pi:ℝ):ℂ)*Complex.I) 0 := by
  have h := ((((hasDerivAt_id (0:ℝ)).const_mul (-2*Real.pi)).ofReal_comp).mul_const Complex.I).cexp
  change HasDerivAt (fun t : ℝ↦Complex.exp (((-2*Real.pi*t:ℝ):ℂ)*Complex.I)) _ 0
  simpa only [id_eq,zero_mul,mul_zero,Complex.ofReal_zero,Complex.exp_zero,mul_one,one_mul] using h

/-- Check the actual native period detector on negative winding.
The determined integer is -1, not its absolute value. -/
theorem raw_period_rate_preserves_negative_sign :
    ∃ k : ℤ,k = -1 ∧ ∀ t : ℝ,reverseCircle t=Circle.exp (2*Real.pi*(k:ℝ)*t) := by
  have h1 : reverseCircle 1=1 := by
    change Circle.exp (-2*Real.pi*1)=1
    rw [mul_one]
    convert Circle.exp_int_mul_two_pi (-1) using 1
    norm_num
  obtain ⟨k,hk,hkAll⟩ := actualPeriodicCircleParameter_integer_rate reverseCircle
    (by simp [reverseCircle]) h1 reverseCircle_mul _ reverseCircle_jet
  have h := congrArg Complex.im hk
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.ofReal_im,Complex.I_re,
    mul_one,mul_zero,add_zero] at h
  have hm : (2*Real.pi)*(-1:ℝ)=(2*Real.pi)*(k:ℝ) := by linarith
  refine ⟨k,?_,hkAll⟩
  have he := mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ)≠0) Real.pi_ne_zero) hm
  exact_mod_cast he.symm

def A : Matrix Unit Unit ℤ := fun _ _↦-1
theorem actualRawA_injective : Injective (integerTorusHom A) := by
  intro a b h
  have q := congrFun h ()
  have q' : (a ())⁻¹=(b ())⁻¹ := by
    simpa [integerTorusHom,A] using q
  funext k
  cases k
  exact inv_injective q'

/-- A genuine nontrivial sign-reversing torus isomorphism gives
the actual original primitive integer vector -1. -/
theorem raw_faithful_integer_basis_negative :
    actualFaithfulCharacterPrimitiveBasis A rfl actualRawA_injective () ()= -1 := by
  have h := congrFun (actualFaithfulCharacterPrimitiveBasis_read A rfl actualRawA_injective ()) ()
  change (∑ i : Unit,(-1:ℤ)*actualFaithfulCharacterPrimitiveBasis A rfl actualRawA_injective () i)=
    ((Pi.single () (1:ℤ):Unit→ℤ) ()) at h
  rw [Fintype.sum_unique,neg_one_mul,Pi.single_eq_same] at h
  have hh := congrArg (fun z : ℤ ↦ -z) h
  simpa only [neg_neg] using hh

theorem raw_actual_faithful_normalized_half :
    integerTorusHom A
      (CannasHarness.Smooth.Ch27ClosedLiftLattice.actualTorusPeriodization
        ((1/2:ℝ)•CannasHarness.Smooth.Ch27ClosedLiftLattice.realIntegerLatticePoint
          (actualFaithfulCharacterPrimitiveBasis A rfl actualRawA_injective ()))) ()=
        Circle.exp Real.pi := by
  have h := congrFun (actualFaithfulCharacterPrimitive_normalized A rfl actualRawA_injective () (1/2:ℝ)) ()
  rw [Pi.mulSingle_eq_same,show 2*Real.pi*(1/2)=Real.pi by ring] at h
  exact h

end CannasHarness.MarkedCharacterLatticeRAW

#print axioms CannasHarness.Chapter28ActualPeriodicCharacterIntegralRate.actualCircleParameter_initial_derivative_imag
#print axioms CannasHarness.Chapter28ActualPeriodicCharacterIntegralRate.actualPeriodicCircleParameter_integer_rate
#print axioms CannasHarness.Chapter28ActualStockCharacterIntegerMatrix.actualStockSinglePeriodLine
#print axioms CannasHarness.Chapter28ActualStockCharacterIntegerMatrix.actualStockSinglePeriodLine_coordinate
#print axioms CannasHarness.Chapter28ActualStockCharacterIntegerMatrix.actualStockSinglePeriodLine_native_smooth
#print axioms CannasHarness.Chapter28ActualStockCharacterIntegerMatrix.actualStockCharacterSingleDerivative
#print axioms CannasHarness.Chapter28ActualStockCharacterIntegerMatrix.actualStockCharacter_has_native_integer_row
#print axioms CannasHarness.Chapter28ActualStockCharacterIntegerMatrix.actualStockCharacters_have_native_integer_matrix
#print axioms CannasHarness.Chapter28ActualMarkedOriginalCharacterFrame.actualMarkedNativeOrthonormalBasis
#print axioms CannasHarness.Chapter28ActualMarkedOriginalCharacterFrame.actualMarkedNativeOrthonormalCharacter
#print axioms CannasHarness.Chapter28ActualMarkedOriginalCharacterFrame.actualMarkedNativeOrthonormalCharacter_action
#print axioms CannasHarness.Chapter28ActualMarkedOriginalCharacterFrame.actualMarkedNativeOrthonormalCharacter_rayleigh
#print axioms CannasHarness.Chapter28ActualMarkedOriginalCharacterFrame.actualMarkedNativeOrthonormalCharacter_contMDiff
#print axioms CannasHarness.Chapter28ActualMarkedOriginalCharacterFrame.actualMarkedOriginalCharacterFrame
#print axioms CannasHarness.Chapter28ActualMarkedOriginalCharacterFrame.actualMarkedOriginalCharacterFrame_action
#print axioms CannasHarness.Chapter28ActualMarkedOriginalCharacterFrame.actualMarkedOriginalCharacterFrame_form
#print axioms CannasHarness.Chapter28ActualFaithfulIntegerTorusLattice.actualPeriodization_one_exact_integer_lift
#print axioms CannasHarness.Chapter28ActualFaithfulIntegerTorusLattice.actualCharacterMatrixRealLinear
#print axioms CannasHarness.Chapter28ActualFaithfulIntegerTorusLattice.actualCharacterMatrixRealLinear_cast
#print axioms CannasHarness.Chapter28ActualFaithfulIntegerTorusLattice.actualCharacterMatrix_periodization
#print axioms CannasHarness.Chapter28ActualFaithfulIntegerTorusLattice.actualFaithfulIntegerTorus_real_injective
#print axioms CannasHarness.Chapter28ActualFaithfulIntegerTorusLattice.actualFaithfulIntegerTorus_integral_bijective
#print axioms CannasHarness.Chapter28ActualFaithfulIntegerTorusLattice.actualFaithfulCharacterLatticeEquiv
#print axioms CannasHarness.Chapter28ActualFaithfulIntegerTorusLattice.actualFaithfulCharacterPrimitiveBasis
#print axioms CannasHarness.Chapter28ActualFaithfulIntegerTorusLattice.actualFaithfulCharacterPrimitiveBasis_read
#print axioms CannasHarness.Chapter28ActualFaithfulIntegerTorusLattice.actualFaithfulCharacterPrimitive_normalized
#print axioms CannasHarness.MarkedCharacterLatticeRAW.raw_original_character_frame_area
#print axioms CannasHarness.MarkedCharacterLatticeRAW.raw_period_rate_preserves_negative_sign
#print axioms CannasHarness.MarkedCharacterLatticeRAW.raw_faithful_integer_basis_negative
#print axioms CannasHarness.MarkedCharacterLatticeRAW.raw_actual_faithful_normalized_half
