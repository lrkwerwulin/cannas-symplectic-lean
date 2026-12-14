import CannasHarness.Chapter21ActualOrthogonalExponential
import CannasHarness.Chapter21ActualRealMatrixAdjoint

/-! Cannas §21.5 p139 b002. Native derivative of conjugation on the
original O(n) Gram manifold and actual Gram tangent derivative of
Ad(exp(tX))(Y). The previously certified ambient real matrix identity
is used only after comparing the two literal ambient curves. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Function Matrix
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator
namespace CannasHarness.Chapter21ActualOrthogonalNativeAdjoint
open CannasHarness.Chapter21ActualOrthogonalGramChart
open CannasHarness.Chapter21ActualOrthogonalGramAtlas
open CannasHarness.Chapter21ActualOrthogonalLieGroup
open CannasHarness.Chapter21ActualOrthogonalExponential
open CannasHarness.Chapter21ActualRealMatrixAdjoint

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ
local notation "O" => Matrix.orthogonalGroup ι ℝ
local notation "K" => GramSkew (ι := ι)
local notation "IO" => 𝓘(ℝ,K)
local notation "IM" => 𝓘(ℝ,M)
local notation "IR" => 𝓘(ℝ,ℝ)
attribute [local instance] nativeOrthogonalChartedSpace nativeOrthogonal_isManifold

/-- The original conjugation in the stock orthogonal matrix group. -/
def orthogonalConjugation (g h : O) : O := g * h * g⁻¹

theorem orthogonalConjugation_one (g : O) : orthogonalConjugation g 1 = 1 := by
  simp [orthogonalConjugation]

theorem orthogonalConjugation_contMDiff (g : O) :
    ContMDiff IO IO ∞ (orthogonalConjugation g) := by
  have h₁ : ContMDiff IO IO ∞ (fun h : O => g * h) :=
    nativeOrthogonal_mul_smooth.comp (contMDiff_const.prodMk contMDiff_id)
  exact nativeOrthogonal_mul_smooth.comp (h₁.prodMk contMDiff_const)

private def conjugationLinear (g : O) : M →L[ℝ] M :=
  ((ContinuousLinearMap.mul ℝ M).flip (g⁻¹).val).comp
    (ContinuousLinearMap.mul ℝ M g.val)

private theorem inclusionDerivAtOne (Y : K) :
    mfderiv IO IM (Subtype.val : O → M) (1 : O) Y = Y.val := by
  rw [nativeOrthogonal_inclusion_mfderiv_apply]
  change (1 : M) * Y.val = Y.val
  exact one_mul _

/-- Definition by the actual manifold derivative of the original group
conjugation, not by selecting a matrix operator in advance. -/
def actualOrthogonalAdjoint (g : O) : K →L[ℝ] K :=
  mfderiv IO IO (orthogonalConjugation g) 1

theorem actualOrthogonalAdjoint_val (g : O) (Y : K) :
    (actualOrthogonalAdjoint g Y).val = g.val * Y.val * (g⁻¹).val := by
  let i : O → M := Subtype.val
  let f := orthogonalConjugation g
  let L := conjugationLinear g
  have hi₁ : MDifferentiableAt IO IM i (f 1) :=
    nativeOrthogonal_inclusion_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hi₂ : MDifferentiableAt IO IM i (1 : O) :=
    nativeOrthogonal_inclusion_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hf : MDifferentiableAt IO IO f (1 : O) :=
    (orthogonalConjugation_contMDiff g).contMDiffAt.mdifferentiableAt (by simp)
  have hC : ContMDiff IM IM ∞ (L : M → M) := L.contDiff.contMDiff
  have hL : MDifferentiableAt IM IM (L : M → M) (i 1) :=
    hC.contMDiffAt.mdifferentiableAt (by simp)
  have h₁ := mfderiv_comp_apply (f := f) (g := i) (1 : O) hi₁ hf Y
  have h₂ := mfderiv_comp_apply (f := i) (g := (L : M → M)) (1 : O) hL hi₂ Y
  have he : i ∘ f = (L : M → M) ∘ i := rfl
  rw [he] at h₁
  have h : mfderiv IO IM i (f 1) (mfderiv IO IO f (1 : O) Y) =
      mfderiv IM IM (L : M → M) (i 1) (mfderiv IO IM i (1 : O) Y) := h₁.symm.trans h₂
  change mfderiv IO IM (Subtype.val : O → M) (orthogonalConjugation g 1)
      (actualOrthogonalAdjoint g Y) =
    mfderiv IM IM (L : M → M) (i 1) (mfderiv IO IM (Subtype.val : O → M) (1 : O) Y) at h
  rw [orthogonalConjugation_one,inclusionDerivAtOne,inclusionDerivAtOne,mfderiv_eq_fderiv,L.fderiv] at h
  exact h

theorem actualOrthogonalAdjoint_at_one (Y : K) : actualOrthogonalAdjoint (1 : O) Y = Y := by
  apply Subtype.ext
  rw [actualOrthogonalAdjoint_val]
  simp

/-- The true matrix commutator, explicitly restricted to the actual
Gram-skew tangent carrier. -/
def gramMatrixCommutator (X Y : K) : K :=
  ⟨X.val * Y.val - Y.val * X.val, (gramSkew_iff _).mpr (by
    have hx := (gramSkew_iff X.val).mp X.property
    have hy := (gramSkew_iff Y.val).mp Y.property
    rw [transpose_sub,transpose_mul,transpose_mul,hx,hy,neg_mul_neg,neg_mul_neg,neg_sub])⟩

omit [DecidableEq ι] in
private theorem gramLinearLift_exists :
    ∃ L : M →L[ℝ] K, ∀ X : K, L X.val = X := by
  let p := gramSkewModel (ι := ι)
  obtain ⟨L,h⟩ := p.subtype.exists_leftInverse_of_injective p.ker_subtype
  refine ⟨L.toContinuousLinearMap,?_⟩
  intro X
  exact congrArg (fun T : K →ₗ[ℝ] K => T X) h

/-- Exact equality of the actual ambient native-Gram adjoint curve and
the already checked matrix exponential conjugation formula. -/
private theorem same_ambient_adjoint_clock (X Y : K) (t : ℝ) :
    glAdjointLinear (glExp X.val t) Y.val =
      (actualOrthogonalAdjoint (actualOrthogonalExp X t) Y).val := by
  rw [glExp_adjoint_formula,actualOrthogonalAdjoint_val,actualOrthogonalExp_inv,
    actualOrthogonalExp_val,actualOrthogonalExp_val,smul_neg,neg_smul]

/-- The actual adjoint clock derivative on the native Gram tangent,
at any real time. The ambient derivative is lifted back to this exact
tangent carrier, so the result is not merely equality of matrix entries. -/
theorem actualOrthogonalAdjointExp_hasDerivAt (X Y : K) (t : ℝ) :
    HasDerivAt (fun s : ℝ => actualOrthogonalAdjoint (actualOrthogonalExp X s) Y)
      (gramMatrixCommutator X (actualOrthogonalAdjoint (actualOrthogonalExp X t) Y)) t := by
  obtain ⟨L,hL⟩ := gramLinearLift_exists (ι := ι)
  have h := glExp_actual_adjoint_hasDerivAt X.val Y.val t
  simp only [same_ambient_adjoint_clock X Y] at h
  have hh := L.hasFDerivAt.comp_hasDerivAt t h
  change HasDerivAt (fun s : ℝ => L (actualOrthogonalAdjoint (actualOrthogonalExp X s) Y).val)
    (L (gramMatrixCommutator X (actualOrthogonalAdjoint (actualOrthogonalExp X t) Y)).val) t at hh
  simpa only [hL] using hh

/-- Literal printed §21.5 exercise in all finite O(n) Gram models. -/
theorem actualOrthogonalAdjointExp_bracket (X Y : K) :
    (mfderiv IR IO (fun s : ℝ => actualOrthogonalAdjoint (actualOrthogonalExp X s) Y)
      (0 : ℝ) (1 : ℝ) : K) = gramMatrixCommutator X Y := by
  have h := actualOrthogonalAdjointExp_hasDerivAt X Y 0
  rw [actualOrthogonalExp_zero,actualOrthogonalAdjoint_at_one] at h
  rw [mfderiv_eq_fderiv,h.hasFDerivAt.fderiv]
  exact one_smul ℝ _

#print axioms orthogonalConjugation_contMDiff
#print axioms actualOrthogonalAdjoint_val
#print axioms actualOrthogonalAdjoint_at_one
#print axioms gramMatrixCommutator
#print axioms actualOrthogonalAdjointExp_hasDerivAt
#print axioms actualOrthogonalAdjointExp_bracket
end CannasHarness.Chapter21ActualOrthogonalNativeAdjoint
