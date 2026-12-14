import CannasHarness.Chapter21ActualHW16HermitianConjugationGenerator
import CannasHarness.Chapter26ActualUNativeLieGroup

/-! The original U(n) action is jointly smooth for the actual native
unitary atlas and the real Hermitian matrix space, not merely an
algebraic action or smoothness on a fixed orbit. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Matrix Set Function Filter Topology IsManifold
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch21HW16.NativeConjugation
open Ch26SpecialUnitary Ch26FullUnitary

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ
local notation "G" => Matrix.unitaryGroup n ℂ
local notation "H" => selfAdjoint M
local notation "K" => URealSkew n
local notation "IU" => 𝓘(ℝ,K)
local notation "IM" => 𝓘(ℝ,M)
local notation "IH" => 𝓘(ℝ,↥H)
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction
attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold actualU_native_lieGroup
local instance : ContinuousSMul ℝ H :=
  inferInstanceAs (ContinuousSMul ℝ (selfAdjoint.submodule ℝ M))

/-- The evaluation in the original action, on the genuine product of
the actual unitary group and the original Hermitian subspace. -/
def hw16NativeConjugationEval (p : G × H) : H := p.1 • p.2

theorem hw16NativeConjugationEval_matrix (A : G) (ξ : H) :
    (hw16NativeConjugationEval (A,ξ)).val = A.val * ξ.val * A.valᴴ := rfl

omit [DecidableEq n] in
private theorem hermitianMatrix_smooth :
    ContMDiff IH IM ∞ (fun ξ : H => ξ.val) :=
  (selfAdjoint.submodule ℝ M).subtypeL.contDiff.contMDiff

omit [Fintype n] [DecidableEq n] in
private theorem hermitianPart_of_actual (ξ : H) :
    selfAdjointPartL ℝ M ξ.val = ξ := by
  apply Subtype.ext
  have h : IsSelfAdjoint ξ.val := selfAdjoint.mem_iff.mp ξ.property
  exact h.coe_selfAdjointPart_apply ℝ

/-- Use a single finite-dimensional ambient map, avoiding nested
manifold multiplication before restricting to the original carrier. -/
private def nativeConjugationAmbient (p : M × M) : M := p.1 * p.2 * p.1ᴴ

private theorem nativeConjugationAmbient_smooth :
    ContDiff ℝ ∞ (nativeConjugationAmbient (n:=n)) := by
  let J : M →L[ℝ] M := suRealAdjointCLM
  have hJ : ContDiff ℝ ∞ (fun p : M × M => J p.1) :=
    J.contDiff.comp contDiff_fst
  exact (contDiff_fst.mul contDiff_snd).mul hJ

theorem hw16NativeConjugationEval_smooth :
    ContMDiff ((IU).prod IH) IH ∞ (hw16NativeConjugationEval (n:=n)) := by
  let P : M →L[ℝ] ↥H := selfAdjointPartL ℝ M
  let f : G × H → M × M := fun p => (p.1.val,p.2.val)
  have h1 : ContMDiff ((IU).prod IH) IM ∞ (fun p : G × H => p.1.val) :=
    actualU_matrix_inclusion_smooth.comp contMDiff_fst
  have h2 : ContMDiff ((IU).prod IH) IM ∞ (fun p : G × H => p.2.val) :=
    hermitianMatrix_smooth.comp contMDiff_snd
  have hf : ContMDiff ((IU).prod IH) 𝓘(ℝ,M × M) ∞ f := h1.prodMk_space h2
  have hP : ContDiff ℝ ∞ (P ∘ nativeConjugationAmbient (n:=n)) :=
    P.contDiff.comp nativeConjugationAmbient_smooth
  have he : (P ∘ nativeConjugationAmbient (n:=n)) ∘ f =
      hw16NativeConjugationEval (n:=n) := by
    funext p
    exact hermitianPart_of_actual (hw16NativeConjugationEval p)
  rw [← he]
  exact hP.contMDiff.comp hf

#print axioms hw16NativeConjugationEval_smooth

theorem hw16NativeConjugationOrbitMap_smooth (ξ : H) :
    ContMDiff IU IH ∞ (fun A : G => A • ξ) := by
  let P : M →L[ℝ] ↥H := selfAdjointPartL ℝ M
  let J : M →L[ℝ] M := suRealAdjointCLM
  let F : M → H := fun A => P (A * ξ.val * J A)
  let G₀ : G → M := fun A => A.val
  have hF : ContDiff ℝ ∞ F :=
    P.contDiff.comp ((contDiff_id.mul contDiff_const).mul J.contDiff)
  have he : F ∘ G₀ = fun A : G => A • ξ := by
    funext a
    exact hermitianPart_of_actual (hw16NativeConjugationEval (a,ξ))
  rw [← he]
  exact hF.contMDiff.comp actualU_matrix_inclusion_smooth

#print axioms hw16NativeConjugationOrbitMap_smooth
end CannasHarness.Smooth.Ch21HW16.NativeConjugation
