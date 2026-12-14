import CannasHarness.Chapter21ActualOrthogonalGramAtlas
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
Cannas da Silva §21.2, PDF136 printed p.128 b002–b003: the actual full
orthogonal matrix group with the same previously verified signed Gram
atlas is a native real Lie group. Inversion is the literal transpose.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

noncomputable section
open Set Function Matrix Topology
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff

namespace CannasHarness.Chapter21ActualOrthogonalLieGroup

open CannasHarness.Chapter21ActualOrthogonalSignSheets
open CannasHarness.Chapter21ActualOrthogonalGramChart
open CannasHarness.Chapter21ActualOrthogonalGramAtlas

attribute [local instance] nativeOrthogonalChartedSpace nativeOrthogonal_isManifold

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ
local notation "O" => Matrix.orthogonalGroup ι ℝ
local notation "K" => GramSkew (ι := ι)
local notation "I" => 𝓘(ℝ,K)
local notation "J" => 𝓘(ℝ,M)

/-- Smoothness into the original orthogonal group follows from smoothness
of its literal matrix coordinates, because the actual chosen target
charts extend smoothly to the ambient matrix space. -/
theorem nativeOrthogonal_smooth_of_matrix
    {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace P] [ChartedSpace H P]
    (IP : ModelWithCorners ℝ E H) [IsManifold IP ∞ P] {f : P → O}
    (hf : ContMDiff IP J ∞ (fun x => (f x).val)) : ContMDiff IP I ∞ f := by
  apply contMDiff_iff_target.mpr
  refine ⟨Topology.IsInducing.subtypeVal.continuous_iff.mpr hf.continuous,?_⟩
  intro Q
  have h : ContMDiff IP I ∞ (fun x => gramChartForwardExtension Q (f x).val) :=
    (gramChartForwardExtension_smooth Q).contMDiff.comp hf
  refine h.contMDiffOn.congr ?_
  intro x _
  rw [Function.comp_apply,nativeOrthogonal_extChartAt]
  exact actualOrthogonalGramChart_forward_extension Q (f x)

/-- The original product has literal matrix product entries. -/
theorem actualOrthogonal_mul_val (Q R : O) : (Q * R).val = Q.val * R.val := rfl

/-- The actual group inverse, not a separately chosen matrix inverse. -/
theorem actualOrthogonal_inv_val (Q : O) : (Q⁻¹).val = Q.valᵀ := by
  have h1 : (Q⁻¹).val * Q.val = (1 : M) := congrArg Subtype.val (inv_mul_cancel Q)
  have h2 : Q.val * Q.valᵀ = 1 := (mem_orthogonalGroup_iff ι ℝ).mp Q.property
  calc
    (Q⁻¹).val = (Q⁻¹).val * 1 := (mul_one _).symm
    _ = (Q⁻¹).val * (Q.val * Q.valᵀ) := by rw [h2]
    _ = ((Q⁻¹).val * Q.val) * Q.valᵀ := (mul_assoc _ _ _).symm
    _ = Q.valᵀ := by rw [h1,one_mul]

theorem nativeOrthogonal_mul_smooth :
    ContMDiff ((I).prod I) I ∞ (fun p : O × O => p.1 * p.2) := by
  apply nativeOrthogonal_smooth_of_matrix ((I).prod I)
  have hp : ContMDiff ((I).prod I) 𝓘(ℝ,M × M) ∞
      (fun p : O × O => (p.1.val,p.2.val)) :=
    (nativeOrthogonal_inclusion_smooth.comp contMDiff_fst).prodMk_space
      (nativeOrthogonal_inclusion_smooth.comp contMDiff_snd)
  have hm : ContDiff ℝ ∞ (fun p : M × M => p.1 * p.2) := contDiff_fst.mul contDiff_snd
  exact hm.comp_contMDiff hp

theorem nativeOrthogonal_inv_smooth :
    ContMDiff I I ∞ (fun Q : O => Q⁻¹) := by
  apply nativeOrthogonal_smooth_of_matrix I
  have hh : (fun Q : O => (Q⁻¹).val) = (fun Q : O => Q.valᵀ) :=
    funext actualOrthogonal_inv_val
  rw [hh]
  let L : M →L[ℝ] M :=
    (Matrix.transposeLinearEquiv ι ι ℝ ℝ).toLinearMap.toContinuousLinearMap
  change ContMDiff I J ∞ ((L : M → M) ∘ ((↑) : O → M))
  exact L.contDiff.comp_contMDiff nativeOrthogonal_inclusion_smooth

/-- The actual full real O(n) on the same unchanged Gram atlas. -/
theorem nativeOrthogonal_lieGroup : LieGroup I ∞ O where
  contMDiff_mul := nativeOrthogonal_mul_smooth
  contMDiff_inv := nativeOrthogonal_inv_smooth

/-- Concrete negative-sheet inputs are in the domains of these verified
native maps. Their product lies in the positive sheet, and their
inverses stay in the negative sheet. -/
theorem nativeOrthogonal_reflected_operations (i j : ι) :
    let Q := coordinateReflection i
    let R := coordinateReflection j
    Q.val.det = -1 ∧ R.val.det = -1 ∧ (Q * R).val.det = 1 ∧ (Q⁻¹).val.det = -1 ∧
    ContMDiffAt ((I).prod I) I ∞ (fun p : O × O => p.1 * p.2) (Q,R) ∧
    ContMDiffAt I I ∞ (fun A : O => A⁻¹) Q := by
  let Q : O := coordinateReflection i
  let R : O := coordinateReflection j
  change Q.val.det = -1 ∧ R.val.det = -1 ∧ (Q * R).val.det = 1 ∧ (Q⁻¹).val.det = -1 ∧ _ ∧ _
  have hQ : Q.val.det = -1 := reflectionMatrix_det i
  have hR : R.val.det = -1 := reflectionMatrix_det j
  refine ⟨hQ,hR,?_,?_,nativeOrthogonal_mul_smooth.contMDiffAt,nativeOrthogonal_inv_smooth.contMDiffAt⟩
  · rw [actualOrthogonal_mul_val,det_mul,hQ,hR]
    norm_num
  · rw [actualOrthogonal_inv_val,det_transpose,hQ]

#print axioms nativeOrthogonal_smooth_of_matrix
#print axioms actualOrthogonal_mul_val
#print axioms actualOrthogonal_inv_val
#print axioms nativeOrthogonal_mul_smooth
#print axioms nativeOrthogonal_inv_smooth
#print axioms nativeOrthogonal_lieGroup
#print axioms nativeOrthogonal_reflected_operations

end CannasHarness.Chapter21ActualOrthogonalLieGroup
