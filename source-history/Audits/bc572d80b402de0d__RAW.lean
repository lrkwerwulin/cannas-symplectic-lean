import CannasHarness.Chapter21ActualHW16NativeOrbitSignedPullback
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix Set Function
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold
open CannasHarness.Smooth.Ch21HW16 CannasHarness.Smooth.Ch21HW16.NativeOrbitProjection
  CannasHarness.Smooth.Ch26FullUnitary
namespace IndependentHW16SignedProjection

attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction
attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold actualU_native_lieGroup
attribute [local instance] hw16OrbitNativeChartedSpace homework16_3_actual_orbit_isManifold

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev U := Matrix.unitaryGroup (Fin 2) ℂ
def eigenvalues (i : Fin 2) : ℂ := if i = 0 then 0 else 1
def ξ : selfAdjoint Mat :=
  ⟨Matrix.diagonal eigenvalues,by
    change star (Matrix.diagonal eigenvalues : Mat) = Matrix.diagonal eigenvalues
    rw [Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.conjTranspose_apply,eigenvalues]⟩
abbrev IU := 𝓘(ℝ,URealSkew (Fin 2))
abbrev IO := 𝓘(ℝ,hw16LiftableOrbitVelocities ξ)

def moveMatrix : Mat := Matrix.single 0 1 1 + Matrix.single 1 0 1
def moveU : U :=
  ⟨moveMatrix,Matrix.mem_unitaryGroup_iff'.mpr (by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [moveMatrix,Matrix.conjTranspose_apply,Matrix.mul_apply,Fin.sum_univ_two])⟩

def X : URealSkew (Fin 2) :=
  ⟨Matrix.single 0 1 1 - Matrix.single 1 0 1,by
    change (Matrix.single 0 1 1 - Matrix.single 1 0 1 : Mat)ᴴ =
      -(Matrix.single 0 1 1 - Matrix.single 1 0 1 : Mat)
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.conjTranspose_apply]⟩

def Y : URealSkew (Fin 2) :=
  ⟨Matrix.single 0 1 Complex.I + Matrix.single 1 0 Complex.I,by
    change (Matrix.single 0 1 Complex.I + Matrix.single 1 0 Complex.I : Mat)ᴴ =
      -(Matrix.single 0 1 Complex.I + Matrix.single 1 0 Complex.I : Mat)
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.conjTranspose_apply]⟩

/-- A sign-sensitive nonzero evaluation on the same native chart at the
moved point with both inputs obtained by the true mfderiv projection. -/
theorem raw_literal_positive_two_at_moved_point :
    let p := actualHermitianOrbitProjection ξ
    let d := mfderiv IU IO p moveU
    hw16OrbitNativeChartTwoForm ξ (p moveU) 0
      ![d (nativeUnitaryLeftTangent moveU X),d (nativeUnitaryLeftTangent moveU Y)] = 2 := by
  have hp := actualOrbitNativeTwoForm_signed_pullback ξ moveU X Y
  dsimp only at hp ⊢
  rw [hp]
  norm_num [X,Y,ξ,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two,eigenvalues,
    Complex.mul_re,Complex.mul_im]

#print axioms raw_literal_positive_two_at_moved_point

end IndependentHW16SignedProjection
