import CannasHarness.Chapter21ActualHW16ProjectiveSignedGap
import Mathlib.Tactic.FinCases

/-! Independent literal tests on actual CP^1 with genuine manifold
tangents at a mixed complex ray. The sign and actual different forms are
checked, not just the existence of nonzero alternating tensors. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold
open CannasHarness.Smooth CannasHarness.Smooth.Ch21HW16
  CannasHarness.Smooth.Ch21HW16.NativeOrbitProjection
  CannasHarness.Smooth.Ch21HW16.OneOutlierForms
  CannasHarness.Smooth.Ch26FullUnitary
open scoped CannasHarness.Smooth.Ch21HW16

namespace IndependentHW16ProjectiveFamily
abbrev N := Fin 2
abbrev M := Matrix N N ℂ
abbrev G := Matrix.unitaryGroup N ℂ
abbrev SK := URealSkew N
abbrev P := Projectivization ℂ (N → ℂ)
abbrev F := hw16ProjectiveModel (0:N)
abbrev IU := 𝓘(ℝ,SK)
abbrev IP := 𝓘(ℝ,F)
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction
attribute [local instance] hw16ProjectiveAffineChartedSpace hw16ProjectiveAffine_isManifold
attribute [local instance] hw16OrbitNativeChartedSpace homework16_3_actual_orbit_isManifold
attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold actualU_native_lieGroup

private def c : ℂ := (1 + Complex.I)/2
private def d : ℂ := (1 - Complex.I)/2
def mixedMatrix : M := Matrix.single 0 0 c + Matrix.single 0 1 c +
  Matrix.single 1 0 (-d) + Matrix.single 1 1 d
def mixedU : G :=
  ⟨mixedMatrix,Matrix.mem_unitaryGroup_iff'.mpr (by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [mixedMatrix,c,d,Matrix.conjTranspose_apply,Matrix.mul_apply,Fin.sum_univ_two,
        Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im] <;>
      apply Complex.ext <;> norm_num [c,d,Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im])⟩

def X : SK :=
  ⟨Matrix.single 1 0 1 - Matrix.single 0 1 1,by
    change (Matrix.single 1 0 1 - Matrix.single 0 1 1 : M)ᴴ =
      -(Matrix.single 1 0 1 - Matrix.single 0 1 1 : M)
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.conjTranspose_apply]⟩

def Y : SK :=
  ⟨Matrix.single 0 1 Complex.I + Matrix.single 1 0 Complex.I,by
    change (Matrix.single 0 1 Complex.I + Matrix.single 1 0 Complex.I : M)ᴴ =
      -(Matrix.single 0 1 Complex.I + Matrix.single 1 0 Complex.I : M)
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.conjTranspose_apply]⟩

def p : P := actualColumnLine 0 mixedU
def u : TangentSpace IP p := (mfderiv IU IP (actualColumnLine 0) mixedU)
  (nativeUnitaryLeftTangent mixedU X)
def v : TangentSpace IP p := (mfderiv IU IP (actualColumnLine 0) mixedU)
  (nativeUnitaryLeftTangent mixedU Y)

theorem raw_positive_and_negative_in_same_actual_tangents :
    Form.eval₂ (homework16_4_projectivePairSymplectic (0:N) 3 1 (by norm_num)).form p u v = 4 ∧
    Form.eval₂ (homework16_4_projectivePairSymplectic (0:N) 0 2 (by norm_num)).form p u v = -4 := by
  constructor
  · change Form.eval₂ (hw16OneOutlierProjectiveForm (0:N) 3 1 _) p u v = 4
    unfold p u v
    rw [actualColumnLine_pullback_original_trace (0:N) 3 1 (by norm_num) mixedU X Y]
    norm_num [X,Y,hw16OneOutlierBase,hw16OneOutlier,hw16RealDiagonal,Matrix.trace,Matrix.diag,
      Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im]
  · change Form.eval₂ (hw16OneOutlierProjectiveForm (0:N) 0 2 _) p u v = -4
    unfold p u v
    rw [actualColumnLine_pullback_original_trace (0:N) 0 2 (by norm_num) mixedU X Y]
    norm_num [X,Y,hw16OneOutlierBase,hw16OneOutlier,hw16RealDiagonal,Matrix.trace,Matrix.diag,
      Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im]

theorem raw_common_shift_is_not_a_distinct_form :
    (homework16_4_projectivePairSymplectic (0:N) 3 1 (by norm_num)).form =
    (homework16_4_projectivePairSymplectic (0:N) 7 5 (by norm_num)).form := by
  change hw16OneOutlierProjectiveForm (0:N) 3 1 _ = hw16OneOutlierProjectiveForm (0:N) 7 5 _
  rw [homework16_4_projectivePair_eq_signedGap (0:N) 3 1 (by norm_num),
    homework16_4_projectivePair_eq_signedGap (0:N) 7 5 (by norm_num)]
  norm_num

theorem raw_signed_forms_are_different :
    (homework16_4_projectivePairSymplectic (0:N) 3 1 (by norm_num)).form ≠
    (homework16_4_projectivePairSymplectic (0:N) 0 2 (by norm_num)).form := by
  intro h
  have h' := congrArg (fun B : Form F P 2 => Form.eval₂ B p u v) h
  rw [raw_positive_and_negative_in_same_actual_tangents.1,
    raw_positive_and_negative_in_same_actual_tangents.2] at h'
  norm_num at h'

#print axioms raw_positive_and_negative_in_same_actual_tangents
#print axioms raw_common_shift_is_not_a_distinct_form
#print axioms raw_signed_forms_are_different
end IndependentHW16ProjectiveFamily
