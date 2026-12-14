import CannasHarness.Chapter21ActualHW16NativeOrbitLocalSection
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix Set Function
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold
open CannasHarness.Smooth.Ch21HW16 CannasHarness.Smooth.Ch21HW16.NativeOrbitProjection
  CannasHarness.Smooth.Ch26FullUnitary
namespace IndependentHW16OrbitLocalSection

attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction
attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold actualU_native_lieGroup
attribute [local instance] hw16OrbitNativeChartedSpace homework16_3_actual_orbit_isManifold

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev U := Matrix.unitaryGroup (Fin 2) ℂ
def e (i : Fin 2) : ℂ := if i = 0 then 0 else 2
def ξ : selfAdjoint Mat :=
  ⟨Matrix.diagonal e,by
    change star (Matrix.diagonal e : Mat) = Matrix.diagonal e
    rw [Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.conjTranspose_apply,e]⟩
abbrev O := (MulAction.orbit U ξ : Type)
abbrev IU := 𝓘(ℝ,URealSkew (Fin 2))
abbrev IO := 𝓘(ℝ,hw16LiftableOrbitVelocities ξ)

def phasedFlipMatrix : Mat := Matrix.single 0 1 Complex.I + Matrix.single 1 0 1

def phasedFlip : U :=
  ⟨phasedFlipMatrix,Matrix.mem_unitaryGroup_iff'.mpr (by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [phasedFlipMatrix,Matrix.conjTranspose_apply,Matrix.mul_apply,Fin.sum_univ_two,
        Complex.I_mul_I])⟩

theorem raw_nontrivial_complex_phase_moves_ξ :
    actualHermitianOrbitProjection ξ phasedFlip ≠ actualHermitianOrbitProjection ξ 1 := by
  intro h
  have he := congrArg (fun y : O => y.val.val 0 0) h
  change (phasedFlipMatrix*(Matrix.diagonal e)*phasedFlipMatrixᴴ) 0 0 =
    ((1:Mat)*(Matrix.diagonal e)*(1:Mat)ᴴ) 0 0 at he
  norm_num [phasedFlipMatrix,Matrix.conjTranspose_apply,Matrix.mul_apply,Fin.sum_univ_two,e,
    Complex.I_mul_I,mul_assoc,mul_comm,mul_left_comm] at he

theorem raw_native_section_through_given_unitary :
    ∃ (W : Set O) (s : O → U), IsOpen W ∧ (actualHermitianOrbitProjection ξ phasedFlip) ∈ W ∧
      ContMDiffOn IO IU ∞ s W ∧
      s (actualHermitianOrbitProjection ξ phasedFlip) = phasedFlip ∧
      ∀ z ∈ W, actualHermitianOrbitProjection ξ (s z) = z :=
  ⟨actualOrbitSectionSource ξ phasedFlip,actualOrbitSectionThrough ξ phasedFlip,
    actualOrbitSectionSource_open ξ phasedFlip,actualOrbitSectionSource_center ξ phasedFlip,
    actualOrbitSectionThrough_smoothOn ξ phasedFlip,actualOrbitSectionThrough_center ξ phasedFlip,
    fun _ h => actualOrbitSectionThrough_rightInverseOn ξ phasedFlip h⟩

theorem raw_literal_native_split_with_true_section_derivative
    (v : TangentSpace IO (actualHermitianOrbitProjection ξ phasedFlip)) :
    (mfderiv IU IO (actualHermitianOrbitProjection ξ) phasedFlip)
      ((mfderiv IO IU (actualOrbitSectionThrough ξ phasedFlip)
        (actualHermitianOrbitProjection ξ phasedFlip)) v) = v :=
  actualOrbitProjection_mfderiv_rightInverse ξ phasedFlip v

#print axioms raw_nontrivial_complex_phase_moves_ξ
#print axioms raw_native_section_through_given_unitary
#print axioms raw_literal_native_split_with_true_section_derivative

end IndependentHW16OrbitLocalSection
