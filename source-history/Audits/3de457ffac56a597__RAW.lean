import CannasHarness.Chapter21ActualHW16NativeOrbitCosetKernel
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix Set Function
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold
open CannasHarness.Smooth.Ch21HW16 CannasHarness.Smooth.Ch21HW16.NativeStabilizer
  CannasHarness.Smooth.Ch21HW16.NativeOrbitProjection CannasHarness.Smooth.Ch26FullUnitary
namespace IndependentHW16OrbitCosetKernel

attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction
attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold actualU_native_lieGroup
attribute [local instance] hw16OrbitNativeChartedSpace homework16_3_actual_orbit_isManifold
attribute [local instance] actualStabilizerAtlas actualStabilizerManifold
  actualHermitianStabilizer_native_lieGroup

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev U := Matrix.unitaryGroup (Fin 2) ℂ
def eigenvalues (i : Fin 2) : ℂ := if i = 0 then 0 else 1
def ξ : selfAdjoint Mat :=
  ⟨Matrix.diagonal eigenvalues,by
    change star (Matrix.diagonal eigenvalues : Mat) = Matrix.diagonal eigenvalues
    rw [Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.conjTranspose_apply,eigenvalues]⟩
abbrev O := (MulAction.orbit U ξ : Type)
abbrev S := (hw16HermitianStabilizer ξ : Type)
abbrev K := (hw16HermitianStabilizerTangent ξ : Type)
abbrev IO := 𝓘(ℝ,hw16LiftableOrbitVelocities ξ)
abbrev IS := 𝓘(ℝ,K)
abbrev IU := 𝓘(ℝ,URealSkew (Fin 2))
abbrev IM := 𝓘(ℝ,Mat)

def flipMatrix : Mat := Matrix.single 0 1 1 + Matrix.single 1 0 1

def flipUnitary : U :=
  ⟨flipMatrix,Matrix.mem_unitaryGroup_iff'.mpr (by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [flipMatrix,Matrix.conjTranspose_apply,Matrix.mul_apply,Fin.sum_univ_two])⟩

theorem raw_flip_moves_original_orbit_point :
    actualHermitianOrbitProjection ξ flipUnitary ≠ actualHermitianOrbitProjection ξ 1 := by
  intro h
  have he := congrArg (fun y : O => y.val.val 0 0) h
  change (flipMatrix*(Matrix.diagonal eigenvalues)*flipMatrixᴴ) 0 0 =
    ((1:Mat)*(Matrix.diagonal eigenvalues)*(1:Mat)ᴴ) 0 0 at he
  norm_num [flipMatrix,Matrix.conjTranspose_apply,Matrix.mul_apply,Fin.sum_univ_two,eigenvalues] at he

theorem raw_same_native_tangent_kernel_at_flip (v : TangentSpace IU flipUnitary) :
    (mfderiv IU IO (actualHermitianOrbitProjection ξ) flipUnitary) v = 0 ↔
      ∃ u : K, (mfderiv IS IU (fun h : S => flipUnitary * h.val) 1) u = v := by
  have h := actualHermitianOrbitProjection_ker_eq_actualCosetTangent ξ flipUnitary
  change v ∈ LinearMap.ker (mfderiv IU IO (actualHermitianOrbitProjection ξ) flipUnitary).toLinearMap ↔
    v ∈ LinearMap.range (mfderiv IS IU (actualOrbitCosetInclusion ξ flipUnitary) 1).toLinearMap
  rw [h]

def rawNoncentralTangent : URealSkew (Fin 2) :=
  ⟨Matrix.single 0 1 1 - Matrix.single 1 0 1,by
    change (Matrix.single 0 1 1 - Matrix.single 1 0 1 : Mat)ᴴ =
      -(Matrix.single 0 1 1 - Matrix.single 1 0 1 : Mat)
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.conjTranspose_apply]⟩

theorem raw_noncentral_direction_remains_outside_kernel :
    (mfderiv IU IO (actualHermitianOrbitProjection ξ) flipUnitary)
      (nativeUnitaryLeftTangent flipUnitary rawNoncentralTangent) ≠ 0 := by
  intro hz
  have h := (actualOrbitProjection_leftTangent_zero_iff ξ flipUnitary rawNoncentralTangent).mp hz
  have hc := (nativeOrbitProjection_mfderiv_zero_iff_ambient ξ 1 rawNoncentralTangent).mp h
  rw [actualOrbitMatrixProjection_mfderiv_one] at hc
  have he := congrArg (fun A : Mat => A 0 1) hc
  change ((rawNoncentralTangent.val * Matrix.diagonal eigenvalues) -
    (Matrix.diagonal eigenvalues * rawNoncentralTangent.val)) 0 1 = (0:Mat) 0 1 at he
  norm_num [rawNoncentralTangent,Matrix.mul_diagonal,Matrix.diagonal_mul,eigenvalues] at he

#print axioms raw_flip_moves_original_orbit_point
#print axioms raw_same_native_tangent_kernel_at_flip
#print axioms raw_noncentral_direction_remains_outside_kernel

end IndependentHW16OrbitCosetKernel
