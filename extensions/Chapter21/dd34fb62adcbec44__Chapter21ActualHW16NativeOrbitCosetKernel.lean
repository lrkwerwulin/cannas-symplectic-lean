import CannasHarness.Chapter21ActualHW16NativeOrbitProjectionKernel

/-! Actual fibers are left translates of the original stabilizer. Left translating
the checked identity diagram gives the native exact kernel at every
point of the original orbit projection. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix Set Function Filter Topology IsManifold
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch21HW16.NativeOrbitProjection

open Ch26FullUnitary NativeStabilizer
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

def actualOrbitCosetInclusion (ξ : H) (A : G) (h : S[ξ]) : G := A * actualStabilizerInclusion ξ h

theorem actualOrbitCosetInclusion_smooth (ξ : H) (A : G) :
    ContMDiff IS[ξ] IU ∞ (actualOrbitCosetInclusion ξ A) :=
  (contMDiff_mul_left (I := IU) (n := ∞) (a := A)).comp (actualStabilizerInclusion_smooth ξ)

theorem actualOrbitCosetInclusion_one (ξ : H) (A : G) :
    actualOrbitCosetInclusion ξ A 1 = A := mul_one A

/-- Equality in the very same embedded orbit, not another orbit proxy:
a fiber is the literal left translate of the original stabilizer. -/
theorem actualOrbitProjection_fiber (ξ : H) (A : G) :
    {B : G | actualHermitianOrbitProjection ξ B = actualHermitianOrbitProjection ξ A} =
      Set.range (actualOrbitCosetInclusion ξ A) := by
  ext B
  constructor
  · intro h
    have hB : B • ξ = A • ξ := congrArg (fun q : O[ξ] => q.val) h
    have hC : (A⁻¹ * B) • ξ = ξ := by rw [mul_smul,hB,← mul_smul,inv_mul_cancel,one_smul]
    have hp : A⁻¹ * B ∈ hw16HermitianStabilizer ξ := hC
    refine ⟨⟨A⁻¹ * B,hp⟩,?_⟩
    change A*(A⁻¹*B) = B
    rw [← mul_assoc,mul_inv_cancel,one_mul]
  · rintro ⟨s,rfl⟩
    have hs : s.val • ξ = ξ := s.property
    apply Subtype.ext
    change (A*s.val) • ξ = A • ξ
    rw [mul_smul,hs]

/-- Tangent of the actual left translation between the two original
native unitary tangent spaces. -/
def nativeUnitaryLeftTangent (A : G) : TangentSpace IU (1:G) →L[ℝ] TangentSpace IU A :=
  mfderiv IU IU (fun B : G => A*B) (1:G)

theorem nativeUnitaryLeftTangent_bijective (A : G) :
    Bijective (nativeUnitaryLeftTangent A) := by
  let L : G → G := fun B => A*B
  let M : G → G := fun B => A⁻¹*B
  have hL (x : G) : MDifferentiableAt IU IU L x :=
    (contMDiff_mul_left (I := IU) (n := ∞) (a := A)).contMDiffAt.mdifferentiableAt (by simp)
  have hM (x : G) : MDifferentiableAt IU IU M x :=
    (contMDiff_mul_left (I := IU) (n := ∞) (a := A⁻¹)).contMDiffAt.mdifferentiableAt (by simp)
  have h1 : M ∘ L = id := funext fun B => by simp [L,M]
  have h2 : L ∘ M = id := funext fun B => by simp [L,M]
  let d := nativeUnitaryLeftTangent A
  let q : TangentSpace IU A →L[ℝ] TangentSpace IU (1:G) := mfderiv IU IU M A
  have hD (g : G) (f : G → G) (hf : f = id) (X : TangentSpace IU g) :
      (show URealSkew n from mfderiv IU IU f g X) = (show URealSkew n from X) := by
    let value (F : G → G) : URealSkew n := mfderiv IU IU F g X
    have hi : value id = (show URealSkew n from X) :=
      DFunLike.congr_fun (mfderiv_id (I := IU) (x := g)) X
    exact (congrArg value hf).trans hi
  have hleft (X : TangentSpace IU (1:G)) : q (d X) = X := by
    calc
      _ = mfderiv IU IU (M ∘ L) (1:G) X :=
        (mfderiv_comp_apply_of_eq (1:G) (hM A) (hL 1) (mul_one A) X).symm
      _ = _ := hD 1 (M ∘ L) h1 X
  have hright (X : TangentSpace IU A) : d (q X) = X := by
    calc
      _ = mfderiv IU IU (L ∘ M) A X :=
        (mfderiv_comp_apply_of_eq A (hL 1) (hM A) (inv_mul_cancel A) X).symm
      _ = _ := hD A (L ∘ M) h2 X
  exact ⟨HasLeftInverse.injective ⟨q,hleft⟩,HasRightInverse.surjective ⟨q,hright⟩⟩

def unitaryConjugationLinear (A : G) : Mat →L[ℝ] Mat :=
  (uAmbientRightLinear A.valᴴ).comp (uAmbientLeftLinear A.val)

theorem unitaryConjugationLinear_apply (A : G) (X : Mat) :
    unitaryConjugationLinear A X = A.val * X * A.valᴴ := rfl

theorem unitaryConjugationLinear_injective (A : G) :
    Injective (unitaryConjugationLinear A) := by
  have hA : A.valᴴ*A.val = 1 := Unitary.star_mul_self_of_mem A.property
  change Injective (fun X : Mat => (A.val*X)*A.valᴴ)
  exact (Matrix.mul_left_injective_of_inv A.valᴴ A.val hA).comp
    (Matrix.mul_right_injective_of_inv A.valᴴ A.val hA)

theorem actualOrbitMatrixProjection_mul (ξ : H) (A B : G) :
    actualOrbitMatrixProjection ξ (A*B) =
      unitaryConjugationLinear A (actualOrbitMatrixProjection ξ B) := by
  change (A.val*B.val)*ξ.val*(A.val*B.val)ᴴ =
    A.val*(B.val*ξ.val*B.valᴴ)*A.valᴴ
  rw [Matrix.conjTranspose_mul]
  simp only [mul_assoc]

theorem actualOrbitMatrixProjection_leftTangent (ξ : H) (A : G)
    (X : TangentSpace IU (1:G)) :
    (mfderiv IU IM (actualOrbitMatrixProjection ξ) A) (nativeUnitaryLeftTangent A X) =
      unitaryConjugationLinear A ((mfderiv IU IM (actualOrbitMatrixProjection ξ) 1) X) := by
  let L : G → G := fun B => A*B
  let U := actualOrbitMatrixProjection ξ
  let C := unitaryConjugationLinear A
  have hU (B : G) : MDifferentiableAt IU IM U B :=
    (actualOrbitMatrixProjection_smooth ξ B).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt IU IU L (1:G) :=
    (contMDiff_mul_left (I := IU) (n := ∞) (a := A)).contMDiffAt.mdifferentiableAt (by simp)
  have hC : MDifferentiableAt IM IM C (U 1) :=
    C.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have he : U ∘ L = C ∘ U := funext fun B => actualOrbitMatrixProjection_mul ξ A B
  calc
    _ = mfderiv IU IM (U ∘ L) (1:G) X :=
      (mfderiv_comp_apply_of_eq (1:G) (hU A) hL (mul_one A) X).symm
    _ = mfderiv IU IM (C ∘ U) (1:G) X := by rw [he]
    _ = _ := by
      rw [mfderiv_comp_apply (1:G) hC (hU 1),C.hasFDerivAt.hasMFDerivAt.mfderiv]
      rfl

theorem actualOrbitProjection_leftTangent_zero_iff (ξ : H) (A : G)
    (X : TangentSpace IU (1:G)) :
    (mfderiv IU IO[ξ] (actualHermitianOrbitProjection ξ) A) (nativeUnitaryLeftTangent A X) = 0 ↔
      (mfderiv IU IO[ξ] (actualHermitianOrbitProjection ξ) 1) X = 0 := by
  rw [nativeOrbitProjection_mfderiv_zero_iff_ambient,nativeOrbitProjection_mfderiv_zero_iff_ambient,
    actualOrbitMatrixProjection_leftTangent]
  constructor
  · intro h
    apply unitaryConjugationLinear_injective A
    simpa only [map_zero] using h
  · intro h
    rw [h,map_zero]

theorem actualOrbitCosetInclusion_mfderiv_one (ξ : H) (A : G) :
    mfderiv IS[ξ] IU (actualOrbitCosetInclusion ξ A) 1 =
      (nativeUnitaryLeftTangent A).comp
        (mfderiv IS[ξ] IU (actualStabilizerInclusion ξ : S[ξ] → G) 1) := by
  let L : G → G := fun B => A*B
  let i : S[ξ] → G := actualStabilizerInclusion ξ
  have hL : MDifferentiableAt IU IU L (1:G) :=
    (contMDiff_mul_left (I := IU) (n := ∞) (a := A)).contMDiffAt.mdifferentiableAt (by simp)
  have hi : MDifferentiableAt IS[ξ] IU i (1:S[ξ]) :=
    (actualStabilizerInclusion_smooth ξ 1).mdifferentiableAt (by simp)
  exact mfderiv_comp_of_eq hL hi rfl

private theorem actualOrbitCosetInclusion_mfderiv_one_apply (ξ : H) (A : G) (v : K[ξ]) :
    (mfderiv IS[ξ] IU (actualOrbitCosetInclusion ξ A) 1) v =
      nativeUnitaryLeftTangent A ((mfderiv IS[ξ] IU (actualStabilizerInclusion ξ : S[ξ] → G) 1) v) :=
  congrArg (fun L : K[ξ] →L[ℝ] TangentSpace IU A => L v)
    (actualOrbitCosetInclusion_mfderiv_one ξ A)

/-- Actual native exactness at every unitary matrix, with tangent target
the same established original embedded orbit. -/
theorem actualHermitianOrbitProjection_ker_eq_actualCosetTangent (ξ : H) (A : G) :
    LinearMap.ker (mfderiv IU IO[ξ] (actualHermitianOrbitProjection ξ) A).toLinearMap =
      LinearMap.range (mfderiv IS[ξ] IU (actualOrbitCosetInclusion ξ A) 1).toLinearMap := by
  ext W
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  change (mfderiv IU IO[ξ] (actualHermitianOrbitProjection ξ) A) W = 0 ↔
    ∃ v : K[ξ], (mfderiv IS[ξ] IU (actualOrbitCosetInclusion ξ A) 1) v = W
  constructor
  · intro h
    rcases (nativeUnitaryLeftTangent_bijective A).2 W with ⟨u,rfl⟩
    have hU := (actualOrbitProjection_leftTangent_zero_iff ξ A u).mp h
    have hR : u ∈ LinearMap.range
        (mfderiv IS[ξ] IU (actualStabilizerInclusion ξ : S[ξ] → G) 1).toLinearMap := by
      rw [← actualHermitianOrbitProjection_ker_at_one ξ]
      exact hU
    obtain ⟨v,hv⟩ := hR
    refine ⟨v,?_⟩
    rw [actualOrbitCosetInclusion_mfderiv_one_apply ξ A v]
    exact congrArg (nativeUnitaryLeftTangent A) hv
  · rintro ⟨v,rfl⟩
    rw [actualOrbitCosetInclusion_mfderiv_one_apply ξ A v]
    apply (actualOrbitProjection_leftTangent_zero_iff ξ A _).mpr
    have hr : (mfderiv IS[ξ] IU (actualStabilizerInclusion ξ : S[ξ] → G) 1) v ∈
        LinearMap.range (mfderiv IS[ξ] IU (actualStabilizerInclusion ξ : S[ξ] → G) 1).toLinearMap :=
      ⟨v,rfl⟩
    rw [← actualHermitianOrbitProjection_ker_at_one ξ] at hr
    exact hr

#print axioms actualOrbitProjection_fiber
#print axioms nativeUnitaryLeftTangent_bijective
#print axioms actualOrbitProjection_leftTangent_zero_iff
#print axioms actualOrbitCosetInclusion_mfderiv_one
#print axioms actualHermitianOrbitProjection_ker_eq_actualCosetTangent

end CannasHarness.Smooth.Ch21HW16.NativeOrbitProjection
