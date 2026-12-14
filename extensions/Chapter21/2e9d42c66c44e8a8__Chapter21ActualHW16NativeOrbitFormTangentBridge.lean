import CannasHarness.Chapter21ActualHW16NativeOrbitCosetKernel

/-! Relate the ambient velocity used in the old actual orbit form to the
genuine mfderiv of the original orbit inclusion and projection. This does
not construct or re-prove the existing symplectic form. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix Set Function Filter Topology IsManifold
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch21HW16.NativeOrbitProjection

open Ch26FullUnitary
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "H" => selfAdjoint Mat
local notation "G" => Matrix.unitaryGroup n ℂ
local notation "O[" ξ "]" => (MulAction.orbit G ξ : Type _)
local notation "T[" ξ "]" => (hw16LiftableOrbitVelocities ξ : Type _)
local notation "IO[" ξ "]" => 𝓘(ℝ,T[ξ])
local notation "IU" => 𝓘(ℝ,URealSkew n)
local notation "IM" => 𝓘(ℝ,Mat)

attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction
attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold actualU_native_lieGroup
attribute [local instance] hw16OrbitNativeChartedSpace homework16_3_actual_orbit_isManifold
local instance : ContinuousSMul ℝ H :=
  inferInstanceAs (ContinuousSMul ℝ (selfAdjoint.submodule ℝ Mat))

theorem orbitNativeChart_zero_mem_target (ξ : H) (y : O[ξ]) :
    (0 : T[ξ]) ∈ (hw16OrbitNativeChart ξ y).target := by
  have h := (hw16OrbitNativeChart ξ y).map_source (hw16OrbitNativeChart_source_self ξ y)
  rw [hw16OrbitNativeChart_self ξ y] at h
  exact h

theorem orbitNativeChart_symm_zero (ξ : H) (y : O[ξ]) :
    (hw16OrbitNativeChart ξ y).symm 0 = y := by
  rw [← hw16OrbitNativeChart_self ξ y]
  exact (hw16OrbitNativeChart ξ y).left_inv (hw16OrbitNativeChart_source_self ξ y)

/-- The literal chart-centered velocity entering the existing closed
trace form is the actual ambient native differential of the inclusion. -/
theorem orbitMatrixReadout_mfderiv_eq_chartTangent (ξ : H) (y : O[ξ]) (v : T[ξ]) :
    (mfderiv IO[ξ] IM (orbitMatrixReadout : O[ξ] → Mat) y) v =
      ((hw16OrbitNativeChartTangent ξ y 0 (orbitNativeChart_zero_mem_target ξ y) v : H):Mat) := by
  let j : O[ξ] → Mat := orbitMatrixReadout
  let e := hw16OrbitNativeChart ξ y
  have hd := (orbitMatrixReadout_smooth ξ y).mdifferentiableAt (by simp)
  have he : extChartAt IO[ξ] y = e.toPartialEquiv := by
    rw [extChartAt,OpenPartialHomeomorph.extend,modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl]
    rfl
  have hE0 : extChartAt IO[ξ] y y = 0 := by
    rw [he]
    exact hw16OrbitNativeChart_self ξ y
  have hW : writtenInExtChartAt IO[ξ] IM y j =
      fun X : T[ξ] => orbitHermitianToMatrix (hw16OrbitNativeAmbientCoordinates ξ y X) := by
    funext X
    rw [writtenInExtChartAt,he,extChartAt_model_space_eq_id]
    rfl
  have htan := hw16OrbitNativeAmbientCoordinates_hasFDerivAt ξ y 0
    (orbitNativeChart_zero_mem_target ξ y)
  have hf := (orbitHermitianToMatrix.hasFDerivAt.comp (0:T[ξ])
    htan.differentiableAt.hasFDerivAt).fderiv
  have he' : mfderiv IO[ξ] IM j y =
      (orbitHermitianToMatrix : H →L[ℝ] Mat).comp
        (fderiv ℝ (hw16OrbitNativeAmbientCoordinates ξ y) 0) := by
    rw [hd.mfderiv,ModelWithCorners.range_eq_univ,fderivWithin_univ,hE0,hW]
    exact hf
  exact congrArg (fun D : T[ξ] →L[ℝ] Mat => D v) he'

theorem orbitMatrixReadout_mfderiv_of_projection (ξ : H) (A : G)
    (X : TangentSpace IU A) :
    (mfderiv IO[ξ] IM (orbitMatrixReadout : O[ξ] → Mat) (actualHermitianOrbitProjection ξ A))
      ((mfderiv IU IO[ξ] (actualHermitianOrbitProjection ξ) A) X) =
        (mfderiv IU IM (actualOrbitMatrixProjection ξ) A) X := by
  let p := actualHermitianOrbitProjection ξ
  let j : O[ξ] → Mat := orbitMatrixReadout
  have hp := (actualHermitianOrbitProjection_smooth ξ A).mdifferentiableAt (by simp)
  have hj := (orbitMatrixReadout_smooth ξ (p A)).mdifferentiableAt (by simp)
  exact (mfderiv_comp_apply A hj hp X).symm

#print axioms orbitMatrixReadout_mfderiv_eq_chartTangent
#print axioms orbitMatrixReadout_mfderiv_of_projection

end CannasHarness.Smooth.Ch21HW16.NativeOrbitProjection
