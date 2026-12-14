import CannasHarness.Chapter21ActualHW16NativeOrbitProjection
import CannasHarness.Chapter21ActualHW16CentralizerInclusionTangent

/-! At the genuine identity: the native orbit-map derivative annihilates
exactly the image of the inclusion derivative of the very same stabilizer. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix Set Function Filter Topology IsManifold
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch21HW16.NativeOrbitProjection

open Ch26FullUnitary Ch26SpecialUnitary NativeStabilizer
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "H" => selfAdjoint Mat
local notation "G" => Matrix.unitaryGroup n ℂ
local notation "O[" ξ "]" => (MulAction.orbit G ξ : Type _)
local notation "T[" ξ "]" => (hw16LiftableOrbitVelocities ξ : Type _)
local notation "S[" ξ "]" => (hw16HermitianStabilizer ξ : Type _)
local notation "K[" ξ "]" => (hw16HermitianStabilizerTangent ξ : Type _)
local notation "IO[" ξ "]" => 𝓘(ℝ,T[ξ])
local notation "IS[" ξ "]" => 𝓘(ℝ,K[ξ])
local notation "IU" => 𝓘(ℝ,URealSkew n)
local notation "IM" => 𝓘(ℝ,Mat)

attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction
attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold actualU_native_lieGroup
attribute [local instance] hw16OrbitNativeChartedSpace homework16_3_actual_orbit_isManifold
attribute [local instance] actualStabilizerAtlas actualStabilizerManifold
  actualHermitianStabilizer_native_lieGroup
local instance : ContinuousSMul ℝ H :=
  inferInstanceAs (ContinuousSMul ℝ (selfAdjoint.submodule ℝ Mat))

def actualOrbitMatrixProjection (ξ : H) : G → Mat :=
  orbitMatrixReadout ∘ actualHermitianOrbitProjection ξ

theorem actualOrbitMatrixProjection_smooth (ξ : H) :
    ContMDiff IU IM ∞ (actualOrbitMatrixProjection ξ) :=
  (orbitMatrixReadout_smooth ξ).comp (actualHermitianOrbitProjection_smooth ξ)

theorem ambientConjugation_fderiv_one (ξ : H) (X : Mat) :
    (fderiv ℝ (ambientConjugation ξ) 1) X = X*ξ.val + ξ.val*Xᴴ := by
  let R : Mat →L[ℝ] Mat := uAmbientRightLinear ξ.val
  let A : Mat →L[ℝ] Mat := suRealAdjointCLM
  have hp := (R.hasFDerivAt (x := (1:Mat))).mul' (A.hasFDerivAt (x := (1:Mat)))
  have he : (ambientConjugation ξ) = ((R : Mat → Mat) * (A : Mat → Mat)) := rfl
  rw [he,hp.fderiv]
  change (1*ξ.val)*Xᴴ + (X*ξ.val)*(1:Mat)ᴴ = _
  rw [one_mul,Matrix.conjTranspose_one,mul_one]
  exact add_comm _ _

/-- The actual orbit-map derivative into matrices at the identity is
exactly the book's commutator, with native Gram coordinate normalized
as the literal skew matrix. -/
theorem actualOrbitMatrixProjection_mfderiv_one (ξ : H) (X : URealSkew n) :
    (mfderiv IU IM (actualOrbitMatrixProjection ξ) 1) X =
      X.val*ξ.val - ξ.val*X.val := by
  let A : G → Mat := uNativeMatrixReadout
  let F := ambientConjugation ξ
  have hd : MDifferentiableAt IU IM A 1 :=
    (actualU_matrix_inclusion_smooth 1).mdifferentiableAt (by simp)
  have hFs : ContMDiff IM IM ∞ F := (ambientConjugation_smooth ξ).contMDiff
  have hf : MDifferentiableAt IM IM F (A 1) :=
    hFs.contMDiffAt.mdifferentiableAt (by simp)
  have he := mfderiv_comp (1:G) hf hd
  change mfderiv IU IM (actualOrbitMatrixProjection ξ) 1 =
    (mfderiv IM IM F 1).comp (mfderiv IU IM A 1) at he
  have hA : mfderiv IU IM A 1 = (uSkewModel n).subtypeL :=
    uMatrixReadout_mfderiv_at_one
  have hcomp : (mfderiv IU IM (actualOrbitMatrixProjection ξ) 1) X =
      (mfderiv IM IM F 1) ((mfderiv IU IM A 1) X) :=
    congrArg (fun L : URealSkew n →L[ℝ] Mat => L X) he
  have hXval : (mfderiv IU IM A 1) X = X.val :=
    congrArg (fun L : URealSkew n →L[ℝ] Mat => L X) hA
  rw [hcomp,hXval,mfderiv_eq_fderiv]
  change (fderiv ℝ (ambientConjugation ξ) 1) X.val = _
  rw [ambientConjugation_fderiv_one]
  have hx : X.valᴴ = -X.val := X.property
  rw [hx,mul_neg,sub_eq_add_neg]

theorem nativeOrbitProjection_mfderiv_zero_iff_ambient (ξ : H) (A : G)
    (X : TangentSpace IU A) :
    (mfderiv IU IO[ξ] (actualHermitianOrbitProjection ξ) A) X = 0 ↔
      (mfderiv IU IM (actualOrbitMatrixProjection ξ) A) X = 0 := by
  let p := actualHermitianOrbitProjection ξ
  let j : O[ξ] → Mat := orbitMatrixReadout
  have hp := (actualHermitianOrbitProjection_smooth ξ A).mdifferentiableAt (by simp)
  have hj := (orbitMatrixReadout_smooth ξ (p A)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp A hj hp
  change mfderiv IU IM (actualOrbitMatrixProjection ξ) A =
    (mfderiv IO[ξ] IM j (p A)).comp (mfderiv IU IO[ξ] p A) at hc
  have hcomp : (mfderiv IU IM (actualOrbitMatrixProjection ξ) A) X =
      (mfderiv IO[ξ] IM j (p A)) ((mfderiv IU IO[ξ] p A) X) :=
    congrArg (fun L : TangentSpace IU A →L[ℝ] Mat => L X) hc
  rw [hcomp]
  constructor
  · intro h; rw [h,map_zero]
  · intro h
    apply orbitMatrixReadout_mfderiv_injective ξ (p A)
    simpa only [map_zero] using h

theorem stabilizerInclusion_mfderiv_matrix_value (ξ : H) (v : K[ξ]) :
    ((mfderiv IS[ξ] IU (actualStabilizerInclusion ξ : S[ξ] → G) 1) v).val =
      (mfderiv IS[ξ] IM (stabilizerMatrix : S[ξ] → Mat) 1) v := by
  rw [actualStabilizerInclusion_mfderiv_at_one ξ,actualStabilizerMatrix_mfderiv_at_one ξ]
  rfl

/-- A literal equality of the two submodules of the actual native
tangent space of U(n) at its identity. -/
theorem actualHermitianOrbitProjection_ker_at_one (ξ : H) :
    LinearMap.ker (mfderiv IU IO[ξ] (actualHermitianOrbitProjection ξ) 1).toLinearMap =
      LinearMap.range (mfderiv IS[ξ] IU (actualStabilizerInclusion ξ : S[ξ] → G) 1).toLinearMap := by
  ext X
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  change (mfderiv IU IO[ξ] (actualHermitianOrbitProjection ξ) 1) X = 0 ↔
    ∃ v : K[ξ], (mfderiv IS[ξ] IU (actualStabilizerInclusion ξ : S[ξ] → G) 1) v = X
  rw [nativeOrbitProjection_mfderiv_zero_iff_ambient,actualOrbitMatrixProjection_mfderiv_one]
  have hX : X.val ∈ hw16HermitianStabilizerTangent ξ ↔ X.val*ξ.val - ξ.val*X.val = 0 := by
    rw [hw16Mem_stabilizer_tangent_iff ξ X.val]
    exact and_iff_right X.property
  constructor
  · intro hx
    have hm : X.val ∈ LinearMap.range
        (mfderiv IS[ξ] IM (stabilizerMatrix : S[ξ] → Mat) 1).toLinearMap := by
      rw [actualStabilizerMatrix_mfderiv_range]
      exact hX.mpr hx
    rcases hm with ⟨v,hv⟩
    refine ⟨v,Subtype.ext ?_⟩
    exact (stabilizerInclusion_mfderiv_matrix_value ξ v).trans hv
  · rintro ⟨v,hv⟩
    apply hX.mp
    have hm : X.val ∈ LinearMap.range
        (mfderiv IS[ξ] IM (stabilizerMatrix : S[ξ] → Mat) 1).toLinearMap :=
      ⟨v,(stabilizerInclusion_mfderiv_matrix_value ξ v).symm.trans
        (congrArg (fun Z : URealSkew n => Z.val) hv)⟩
    simpa only [actualStabilizerMatrix_mfderiv_range ξ] using hm

#print axioms ambientConjugation_fderiv_one
#print axioms actualOrbitMatrixProjection_mfderiv_one
#print axioms nativeOrbitProjection_mfderiv_zero_iff_ambient
#print axioms actualHermitianOrbitProjection_ker_at_one

end CannasHarness.Smooth.Ch21HW16.NativeOrbitProjection
