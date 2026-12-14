import CannasHarness.Chapter21ActualHW16NativeOrbitFormTangentBridge

/-! The already constructed closed native form and the already
constructed true orbit projection are related by the original plus-i
formula on the genuine left-translated tangents. -/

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
local notation "SK" => URealSkew n
local notation "O[" ξ "]" => (MulAction.orbit G ξ : Type _)
local notation "T[" ξ "]" => (hw16LiftableOrbitVelocities ξ : Type _)
local notation "IO[" ξ "]" => 𝓘(ℝ,T[ξ])
local notation "IU" => 𝓘(ℝ,SK)
local notation "IM" => 𝓘(ℝ,Mat)

attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction
attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold actualU_native_lieGroup
attribute [local instance] hw16OrbitNativeChartedSpace homework16_3_actual_orbit_isManifold
local instance : ContinuousSMul ℝ H :=
  inferInstanceAs (ContinuousSMul ℝ (selfAdjoint.submodule ℝ Mat))

private theorem orbitConj_mul (A : G) (X Y : Mat) :
    unitaryConjugationLinear A X * unitaryConjugationLinear A Y =
      unitaryConjugationLinear A (X*Y) := by
  have ha : A.valᴴ*A.val = 1 := Unitary.star_mul_self_of_mem A.property
  simp only [unitaryConjugationLinear_apply]
  calc
    _ = A.val * (X * ((A.valᴴ*A.val)*Y)) * A.valᴴ := by simp only [mul_assoc]
    _ = _ := by rw [ha,one_mul]

private theorem orbitConj_trace (A : G) (X : Mat) :
    Matrix.trace (unitaryConjugationLinear A X) = Matrix.trace X := by
  have ha : A.valᴴ*A.val = 1 := Unitary.star_mul_self_of_mem A.property
  rw [unitaryConjugationLinear_apply,Matrix.trace_mul_comm (A.val*X) A.valᴴ,
    ←mul_assoc A.valᴴ A.val X,ha,one_mul]

private theorem orbitConj_literal_trace (A : G) (ξ X Y : Mat) :
    hw16OmegaLiteral (unitaryConjugationLinear A ξ)
      (unitaryConjugationLinear A X) (unitaryConjugationLinear A Y) =
        hw16OmegaLiteral ξ X Y := by
  unfold hw16OmegaLiteral
  rw [orbitConj_mul A X Y,orbitConj_mul A Y X,← (unitaryConjugationLinear A).map_sub,
    orbitConj_mul,orbitConj_trace]

private def conjugateOrbitSkew (A : G) (X : SK) : skewAdjoint Mat :=
  ⟨unitaryConjugationLinear A X.val,by
    change (unitaryConjugationLinear A X.val)ᴴ = -unitaryConjugationLinear A X.val
    have hX : X.valᴴ = -X.val := X.property
    simp only [unitaryConjugationLinear_apply,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,hX,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]⟩

/-- At A, the pointwise native differential applied to the actual
left-translated X is the original lifted Hermitian tangent at q(A). -/
private theorem projectedNativeChartTangent_eq_generator (ξ : H) (A : G)
    (X : TangentSpace IU (1:G)) :
    let y := actualHermitianOrbitProjection ξ A
    let e := hw16OrbitNativeChart ξ y
    let v : T[ξ] := (mfderiv IU IO[ξ] (actualHermitianOrbitProjection ξ) A)
      (nativeUnitaryLeftTangent A X)
    hw16OrbitNativeChartTangent ξ y 0 (orbitNativeChart_zero_mem_target ξ y) v =
      hw16VelocityToRange ((e.symm 0 : O[ξ]):H) (conjugateOrbitSkew A X) := by
  let y := actualHermitianOrbitProjection ξ A
  let e := hw16OrbitNativeChart ξ y
  let v : T[ξ] := (mfderiv IU IO[ξ] (actualHermitianOrbitProjection ξ) A)
    (nativeUnitaryLeftTangent A X)
  have hy : ((e.symm 0 : O[ξ]):H).val = unitaryConjugationLinear A ξ.val :=
    congrArg (fun z : O[ξ] => z.val.val) (orbitNativeChart_symm_zero ξ y)
  dsimp only
  apply Subtype.ext
  apply Subtype.ext
  change ((hw16OrbitNativeChartTangent ξ y 0 (orbitNativeChart_zero_mem_target ξ y) v:H):Mat) =
    (unitaryConjugationLinear A (show SK from X).val)*((e.symm 0 : O[ξ]):H).val -
      ((e.symm 0 : O[ξ]):H).val*(unitaryConjugationLinear A (show SK from X).val)
  rw [← orbitMatrixReadout_mfderiv_eq_chartTangent ξ y v]
  change (mfderiv IO[ξ] IM (orbitMatrixReadout : O[ξ] → Mat) (actualHermitianOrbitProjection ξ A))
      ((mfderiv IU IO[ξ] (actualHermitianOrbitProjection ξ) A) (nativeUnitaryLeftTangent A X)) = _
  rw [orbitMatrixReadout_mfderiv_of_projection ξ A,actualOrbitMatrixProjection_leftTangent ξ A,
    actualOrbitMatrixProjection_mfderiv_one,hy,(unitaryConjugationLinear A).map_sub,
    orbitConj_mul,orbitConj_mul]

/-- Pullback of exactly the original closed/native orbit form by the
actual orbit projection, with the literal printed factor +i and sign. -/
theorem actualOrbitNativeTwoForm_signed_pullback (ξ : H) (A : G)
    (X Y : TangentSpace IU (1:G)) :
    let y := actualHermitianOrbitProjection ξ A
    let d := mfderiv IU IO[ξ] (actualHermitianOrbitProjection ξ) A
    hw16OrbitNativeChartTwoForm ξ y 0
        ![d (nativeUnitaryLeftTangent A X),d (nativeUnitaryLeftTangent A Y)] =
      (Complex.I * Matrix.trace ((((show SK from X).val * (show SK from Y).val) -
        ((show SK from Y).val * (show SK from X).val))*ξ.val)).re := by
  let y := actualHermitianOrbitProjection ξ A
  let e := hw16OrbitNativeChart ξ y
  let d := mfderiv IU IO[ξ] (actualHermitianOrbitProjection ξ) A
  let v : T[ξ] := d (nativeUnitaryLeftTangent A X)
  let w : T[ξ] := d (nativeUnitaryLeftTangent A Y)
  let h₀ := orbitNativeChart_zero_mem_target ξ y
  have hy : ((e.symm 0 : O[ξ]):H).val = unitaryConjugationLinear A ξ.val :=
    congrArg (fun z : O[ξ] => z.val.val) (orbitNativeChart_symm_zero ξ y)
  change hw16OrbitNativeChartTwoForm ξ y 0 ![v,w] =
    (hw16OmegaLiteral ξ.val (show SK from X).val (show SK from Y).val).re
  calc
    _ = hw16ActualHermitianOrbitTwoForm ξ (e.symm 0)
        (hw16OrbitNativeChartTangent ξ y 0 h₀ v) (hw16OrbitNativeChartTangent ξ y 0 h₀ w) :=
      hw16OrbitNativeChartTwoForm_eq_intrinsic ξ y 0 h₀ v w
    _ = (hw16OmegaLiteral ((e.symm 0 : O[ξ]):H).val
        (unitaryConjugationLinear A (show SK from X).val)
        (unitaryConjugationLinear A (show SK from Y).val)).re := by
      have hv := projectedNativeChartTangent_eq_generator ξ A X
      have hw := projectedNativeChartTangent_eq_generator ξ A Y
      change hw16OrbitNativeChartTangent ξ y 0 h₀ v =
        hw16VelocityToRange ((e.symm 0 : O[ξ]):H) (conjugateOrbitSkew A X) at hv
      change hw16OrbitNativeChartTangent ξ y 0 h₀ w =
        hw16VelocityToRange ((e.symm 0 : O[ξ]):H) (conjugateOrbitSkew A Y) at hw
      rw [hv,hw]
      change hw16OrbitVelocityForm ((e.symm 0 : O[ξ]):H)
          (hw16VelocityToRange ((e.symm 0 : O[ξ]):H) (conjugateOrbitSkew A X))
          (hw16VelocityToRange ((e.symm 0 : O[ξ]):H) (conjugateOrbitSkew A Y)) = _
      exact (hw16OrbitVelocityForm_pullback ((e.symm 0 : O[ξ]):H)
        (conjugateOrbitSkew A X) (conjugateOrbitSkew A Y)).trans
          (hw16OmegaRealForm_eq_literal_re _ _ _)
    _ = _ := by rw [hy,orbitConj_literal_trace]

/-- The scalar on the right is the literal complex expression because
the already verified skew-Hermitian trace condition makes it real. -/
theorem actualOrbitNativeTwoForm_signed_pullback_complex (ξ : H) (A : G)
    (X Y : TangentSpace IU (1:G)) :
    let y := actualHermitianOrbitProjection ξ A
    let d := mfderiv IU IO[ξ] (actualHermitianOrbitProjection ξ) A
    (↑(hw16OrbitNativeChartTwoForm ξ y 0
        ![d (nativeUnitaryLeftTangent A X),d (nativeUnitaryLeftTangent A Y)]) : ℂ) =
      Complex.I * Matrix.trace ((((show SK from X).val * (show SK from Y).val) -
        ((show SK from Y).val * (show SK from X).val))*ξ.val) := by
  dsimp only
  refine Complex.ext ?_ ?_
  · exact actualOrbitNativeTwoForm_signed_pullback ξ A X Y
  · exact (hw16OmegaLiteral_real (hw16SelfAdjoint_matrix_eq ξ) (show SK from X).property
      (show SK from Y).property).symm

#print axioms actualOrbitNativeTwoForm_signed_pullback
#print axioms actualOrbitNativeTwoForm_signed_pullback_complex

end CannasHarness.Smooth.Ch21HW16.NativeOrbitProjection
