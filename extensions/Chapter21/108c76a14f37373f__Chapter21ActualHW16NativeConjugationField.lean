import CannasHarness.Chapter21ActualHW16NativeConjugationEvaluation
import CannasHarness.Chapter21ActualHW16HermitianStabilizerVelocities
import CannasHarness.Chapter26ActualUAmbientTangentDerivative

/-! Connect the published actual matrix-exponential generator with the
actual tangent at the identity of the native unitary Lie group. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section
open Matrix Set Function Filter Topology IsManifold
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch21HW16.NativeConjugation
open Ch26FullUnitary

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ
local notation "G" => Matrix.unitaryGroup n ℂ
local notation "H" => selfAdjoint M
local notation "K" => URealSkew n
local notation "IU" => 𝓘(ℝ,K)
local notation "IM" => 𝓘(ℝ,M)
local notation "IH" => 𝓘(ℝ,↥H)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "𝔲" => GroupLieAlgebra IU G
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction
attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold actualU_native_lieGroup
local instance : ContinuousSMul ℝ H :=
  inferInstanceAs (ContinuousSMul ℝ (selfAdjoint.submodule ℝ M))

/-- Exactly the old matrix exponential, now parameterized by the
intrinsic tangent of the actual native unitary group. -/
def hw16NativeUnitaryExp (X : 𝔲) : ℝ → G :=
  hw16UnitaryExpCurve (show K from X).val (show K from X).property

theorem hw16NativeUnitaryExp_zero (X : 𝔲) : hw16NativeUnitaryExp X 0 = 1 :=
  hw16UnitaryExpCurve_zero (show K from X).val (show K from X).property

theorem hw16NativeUnitaryExp_smooth (X : 𝔲) :
    ContMDiff IR IU ∞ (hw16NativeUnitaryExp X) :=
  actualU_smooth_of_matrix_inclusion
    (hw16UnitaryExpCurve_smooth (show K from X).val (show K from X).property).contMDiff

/-- The same actual exponential has original intrinsic derivative X
at the identity, with no factor from the Gram chart. -/
theorem hw16NativeUnitaryExp_mfderiv_zero (X : 𝔲) :
    (show K from (mfderiv IR IU (hw16NativeUnitaryExp X) 0) (1:ℝ)) = (show K from X) := by
  let J := uNativeMatrixReadout (n:=n)
  let c := hw16NativeUnitaryExp X
  let v : K := (mfderiv IR IU c 0) (1:ℝ)
  have hJ : MDifferentiableAt IU IM J (1:G) :=
    (actualU_matrix_inclusion_smooth (1:G)).mdifferentiableAt (by simp)
  have hc := ((hw16NativeUnitaryExp_smooth X) 0).mdifferentiableAt (by simp)
  have hChain := mfderiv_comp_apply_of_eq (0:ℝ) hJ hc (hw16NativeUnitaryExp_zero X) (1:ℝ)
  have hDerivative := (hw16UnitaryExpCurve_hasDerivAt_zero (show K from X).val
    (show K from X).property).hasFDerivAt.hasMFDerivAt.mfderiv
  have hValue : (show M from (mfderiv IR IM (J ∘ c) 0) (1:ℝ)) = (show K from X).val := by
    have h := congrArg (fun L : ℝ →L[ℝ] M => L 1) hDerivative
    exact h.trans (ContinuousLinearMap.toSpanSingleton_apply_one ℝ _)
  have hRead : (mfderiv IU IM J (1:G)) v = v.val :=
    congrArg (fun L : K →L[ℝ] M => L v) (uMatrixReadout_mfderiv_at_one (n:=n))
  exact Subtype.ext (hRead.symm.trans (hChain.symm.trans hValue))

/-- Fundamental field defined by the actual manifold derivative of the
jointly smooth action at the group identity. The base H has its usual
native tangent from its real Hermitian vector space. -/
def hw16NativeConjugationField (X : 𝔲) (ξ : H) : H :=
  (mfderiv IU IH (fun A : G => A • ξ) 1) X

theorem hw16NativeConjugationField_eq_original (X : 𝔲) (ξ : H) :
    hw16NativeConjugationField X ξ =
      hw16HermitianGenerator (show K from X).val (show K from X).property ξ := by
  let q : G → H := fun A => A • ξ
  let c := hw16NativeUnitaryExp X
  let D : K →L[ℝ] H := mfderiv IU IH q (1:G)
  let v : K := (mfderiv IR IU c 0) (1:ℝ)
  have hq := ((hw16NativeConjugationOrbitMap_smooth ξ) 1).mdifferentiableAt (by simp)
  have hc := ((hw16NativeUnitaryExp_smooth X) 0).mdifferentiableAt (by simp)
  have hChain := mfderiv_comp_apply_of_eq (0:ℝ) hq hc (hw16NativeUnitaryExp_zero X) (1:ℝ)
  have hDerivative := (homework16_5_actual_Hermitian_conjugation_generator (show K from X).val
    (show K from X).property ξ).hasFDerivAt.hasMFDerivAt.mfderiv
  have hValue : (show H from (mfderiv IR IH (q ∘ c) 0) (1:ℝ)) =
      hw16HermitianGenerator (show K from X).val (show K from X).property ξ := by
    have h := congrArg (fun L : ℝ →L[ℝ] H => L 1) hDerivative
    exact h.trans (ContinuousLinearMap.toSpanSingleton_apply_one ℝ _)
  have he : v = (show K from X) := hw16NativeUnitaryExp_mfderiv_zero X
  exact (congrArg D he).symm.trans (hChain.symm.trans hValue)

/-- Literal printed commutator, now at an actual native U(n) identity
tangent rather than a prescribed ambient matrix curve alone. -/
theorem hw16NativeConjugationField_matrix (X : 𝔲) (ξ : H) :
    (hw16NativeConjugationField X ξ).val =
      (show K from X).val * ξ.val - ξ.val * (show K from X).val := by
  rw [hw16NativeConjugationField_eq_original]
  rfl

theorem hw16NativeConjugationField_smooth (X : 𝔲) :
    ContDiff ℝ ∞ (hw16NativeConjugationField X) := by
  rw [show hw16NativeConjugationField X =
    hw16HermitianGenerator (show K from X).val (show K from X).property from
    funext (hw16NativeConjugationField_eq_original X)]
  exact hw16HermitianGenerator_smooth _ _

theorem hw16NativeConjugationFlow_smooth (X : 𝔲) :
    ContMDiff ((IR).prod IH) IH ∞ (fun p : ℝ × H => hw16NativeUnitaryExp X p.1 • p.2) := by
  let f : ℝ × H → G × H := fun p => (hw16NativeUnitaryExp X p.1,p.2)
  have h₁ : ContMDiff ((IR).prod IH) IU ∞ (fun p : ℝ × H => hw16NativeUnitaryExp X p.1) :=
    (hw16NativeUnitaryExp_smooth X).comp contMDiff_fst
  have h₂ : ContMDiff ((IR).prod IH) IH ∞ (Prod.snd : ℝ × H → H) := contMDiff_snd
  have hf : ContMDiff ((IR).prod IH) ((IU).prod IH) ∞ f := h₁.prodMk h₂
  change ContMDiff ((IR).prod IH) IH ∞ (hw16NativeConjugationEval ∘ f)
  exact (hw16NativeConjugationEval_smooth (n:=n)).comp hf

theorem hw16NativeConjugationFlow_solves_actual_field (X : 𝔲) (ξ : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ => hw16NativeUnitaryExp X s • ξ)
      (hw16NativeConjugationField X (hw16NativeUnitaryExp X t • ξ)) t := by
  rw [hw16NativeConjugationField_eq_original]
  exact hw16ActualHermitianOrbit_hasDerivAt _ _ ξ t

#print axioms hw16NativeUnitaryExp_mfderiv_zero
#print axioms hw16NativeConjugationField_matrix
#print axioms hw16NativeConjugationField_smooth
#print axioms hw16NativeConjugationFlow_smooth
#print axioms hw16NativeConjugationFlow_solves_actual_field
end CannasHarness.Smooth.Ch21HW16.NativeConjugation
