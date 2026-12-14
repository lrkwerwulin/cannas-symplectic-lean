import CannasHarness.Chapter21ActualOrthogonalLieGroup
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! Cannas §21.5 p139 b002 and §22.1 p142 b001: the literal matrix
exponential is a genuine one-parameter subgroup of the original full
orthogonal group, for each finite dimension. Its derivative is checked
in the installed Gram model, not just the ambient matrix space. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Function Matrix NormedSpace
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator
namespace CannasHarness.Chapter21ActualOrthogonalExponential
open CannasHarness.Chapter21ActualOrthogonalGramChart
open CannasHarness.Chapter21ActualOrthogonalGramAtlas
open CannasHarness.Chapter21ActualOrthogonalLieGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ
local notation "O" => Matrix.orthogonalGroup ι ℝ
local notation "K" => GramSkew (ι := ι)
local notation "IO" => 𝓘(ℝ,K)
local notation "IM" => 𝓘(ℝ,M)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IKR" => ModelWithCorners.prod IO IR
attribute [local instance] nativeOrthogonalChartedSpace nativeOrthogonal_isManifold

private def expMatrix (X : K) (t : ℝ) : M := exp (t • X.val)

private theorem expMatrix_zero (X : K) : expMatrix X 0 = 1 := by
  simp [expMatrix]

private theorem expMatrix_add (X : K) (s t : ℝ) :
    expMatrix X (s+t) = expMatrix X s * expMatrix X t := by
  unfold expMatrix
  rw [add_smul]
  exact exp_add_of_commute (((Commute.refl X.val).smul_left s).smul_right t)

private theorem matrix_exp_transpose (A : M) : (exp A)ᵀ = exp Aᵀ := by
  simp_rw [exp_eq_tsum_rat,transpose_tsum,transpose_smul,transpose_pow]

private theorem expMatrix_transpose (X : K) (t : ℝ) :
    (expMatrix X t)ᵀ = expMatrix X (-t) := by
  have h := (gramSkew_iff X.val).mp X.property
  unfold expMatrix
  rw [matrix_exp_transpose,transpose_smul,h,smul_neg,neg_smul]

private theorem expMatrix_mem_orthogonal (X : K) (t : ℝ) :
    expMatrix X t ∈ Matrix.orthogonalGroup ι ℝ := by
  apply (mem_orthogonalGroup_iff ι ℝ).mpr
  rw [expMatrix_transpose,← expMatrix_add,add_neg_cancel,expMatrix_zero]

/-- The one-parameter curve on the actual stock O(n), for arbitrary
finite index type. No nonemptiness, connectedness or component input. -/
def actualOrthogonalExp (X : K) (t : ℝ) : O :=
  ⟨expMatrix X t,expMatrix_mem_orthogonal X t⟩

theorem actualOrthogonalExp_val (X : K) (t : ℝ) :
    (actualOrthogonalExp X t).val = exp (t • X.val) := rfl

theorem actualOrthogonalExp_zero (X : K) : actualOrthogonalExp X 0 = 1 :=
  Subtype.ext (expMatrix_zero X)

theorem actualOrthogonalExp_add (X : K) (s t : ℝ) :
    actualOrthogonalExp X (s+t) = actualOrthogonalExp X s * actualOrthogonalExp X t :=
  Subtype.ext (expMatrix_add X s t)

theorem actualOrthogonalExp_inv (X : K) (t : ℝ) :
    (actualOrthogonalExp X t)⁻¹ = actualOrthogonalExp X (-t) :=
  Subtype.ext ((actualOrthogonal_inv_val _).trans (expMatrix_transpose X t))

/-- No orientation assumption: the genuine subgroup clock stays in det+1. -/
theorem actualOrthogonalExp_det (X : K) (t : ℝ) :
    (actualOrthogonalExp X t).val.det = 1 := by
  change (expMatrix X t).det = 1
  have h := congrArg Matrix.det
    ((mem_orthogonalGroup_iff ι ℝ).mp (expMatrix_mem_orthogonal X (t/2)))
  rw [det_mul,det_transpose,det_one] at h
  conv_lhs => rw [show t = t/2+t/2 by ring,expMatrix_add,det_mul]
  exact h

private theorem matrixExp_contDiff : ContDiff ℝ ∞ (exp : M → M) :=
  contDiff_iff_contDiffAt.mpr fun A => (exp_analytic (𝕂 := ℝ) A).contDiffAt

/-- Genuinely joint smoothness in (skew generator, time) and on the
original O(n) manifold, not just smoothness of its entries. -/
theorem actualOrthogonalExp_joint_smooth :
    ContMDiff IKR IO ∞ (fun u : K × ℝ => actualOrthogonalExp u.1 u.2) := by
  apply nativeOrthogonal_smooth_of_matrix IKR
  let L : K →L[ℝ] M := (gramSkewModel (ι := ι)).subtypeL
  have hv : ContDiff ℝ ∞ (fun u : K × ℝ => u.1.val) := by
    change ContDiff ℝ ∞ ((L : K → M) ∘ (Prod.fst : K × ℝ → K))
    exact L.contDiff.comp contDiff_fst
  have h : ContDiff ℝ ∞ (fun u : K × ℝ => expMatrix u.1 u.2) :=
    matrixExp_contDiff.comp (contDiff_snd.smul hv)
  have hi : ContMDiff IKR 𝓘(ℝ,K × ℝ) ∞ (fun u : K × ℝ => (u.1,u.2)) :=
    contMDiff_fst.prodMk_space contMDiff_snd
  exact h.contMDiff.comp hi

theorem actualOrthogonalExp_smooth (X : K) :
    ContMDiff IR IO ∞ (actualOrthogonalExp X) :=
  actualOrthogonalExp_joint_smooth.comp (contMDiff_const.prodMk contMDiff_id)

private theorem expMatrix_hasDerivAt (X : K) (t : ℝ) :
    HasDerivAt (expMatrix X) (expMatrix X t * X.val) t :=
  hasDerivAt_exp_smul_const X.val t

/-- The actual tangent of the clock at every time, expressed in the
already selected left-translated Gram tangent model. -/
theorem actualOrthogonalExp_mfderiv_apply_one (X : K) (t : ℝ) :
    (mfderiv IR IO (actualOrthogonalExp X) t (1 : ℝ) : K) = X := by
  let f := actualOrthogonalExp X
  let g : O → M := Subtype.val
  have h₁ : MDifferentiableAt IO IM g (f t) :=
    nativeOrthogonal_inclusion_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt IR IO f t :=
    (actualOrthogonalExp_smooth X).contMDiffAt.mdifferentiableAt (by simp)
  have hc := mfderiv_comp_apply (f := f) (g := g) t h₁ h₂ (1 : ℝ)
  change mfderiv IR IM (expMatrix X) t (1 : ℝ) =
    mfderiv IO IM g (f t) (mfderiv IR IO f t (1 : ℝ)) at hc
  rw [mfderiv_eq_fderiv,(expMatrix_hasDerivAt X t).hasFDerivAt.fderiv] at hc
  change (1 : ℝ) • (expMatrix X t * X.val) =
    mfderiv IO IM g (f t) (mfderiv IR IO f t (1 : ℝ)) at hc
  rw [one_smul] at hc
  apply nativeOrthogonal_inclusion_mfderiv_injective (f t)
  rw [nativeOrthogonal_inclusion_mfderiv_apply (f t) X]
  exact hc.symm

#print axioms actualOrthogonalExp_val
#print axioms actualOrthogonalExp_zero
#print axioms actualOrthogonalExp_add
#print axioms actualOrthogonalExp_inv
#print axioms actualOrthogonalExp_det
#print axioms actualOrthogonalExp_joint_smooth
#print axioms actualOrthogonalExp_mfderiv_apply_one
end CannasHarness.Chapter21ActualOrthogonalExponential
