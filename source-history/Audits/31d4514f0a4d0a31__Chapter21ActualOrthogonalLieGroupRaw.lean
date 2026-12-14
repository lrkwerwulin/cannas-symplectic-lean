import CannasHarness.Chapter21ActualOrthogonalLieGroup

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set Topology Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff

namespace CannasHarness.RAW.Chapter21ActualOrthogonalLieGroup

open CannasHarness.Chapter21ActualOrthogonalSignSheets
open CannasHarness.Chapter21ActualOrthogonalGramChart
open CannasHarness.Chapter21ActualOrthogonalGramAtlas
open CannasHarness.Chapter21ActualOrthogonalLieGroup

attribute [local instance] nativeOrthogonalChartedSpace nativeOrthogonal_isManifold

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "O" => Matrix.orthogonalGroup ι ℝ
local notation "K" => GramSkew (ι := ι)
local notation "I" => 𝓘(ℝ,K)

theorem raw_original_full_orthogonal_lie_group :
    LieGroup I ∞ O ∧ (∀ Q : O, chartAt K Q = actualOrthogonalGramChart Q) ∧
    ContMDiff ((I).prod I) I ∞ (fun p : O × O => p.1 * p.2) ∧
    ContMDiff I I ∞ (fun Q : O => Q⁻¹) ∧
    (∀ Q : O, (Q⁻¹).val = Q.valᵀ) :=
  ⟨nativeOrthogonal_lieGroup,nativeOrthogonal_chartAt,nativeOrthogonal_mul_smooth,
    nativeOrthogonal_inv_smooth,actualOrthogonal_inv_val⟩

theorem raw_full_orthogonal_negative_factor_operations (i j : ι) :
    ∃ Q R : O,
      Q.val = diagonal (fun k => if k = i then (-1 : ℝ) else 1) ∧
      R.val = diagonal (fun k => if k = j then (-1 : ℝ) else 1) ∧
      Q.val.det = -1 ∧ R.val.det = -1 ∧ (Q * R).val.det = 1 ∧ (Q⁻¹).val.det = -1 ∧
      ContMDiffAt ((I).prod I) I ∞ (fun p : O × O => p.1 * p.2) (Q,R) ∧
      ContMDiffAt I I ∞ (fun A : O => A⁻¹) Q := by
  obtain ⟨hQ,hR,hQR,hQI,hM,hI⟩ := nativeOrthogonal_reflected_operations i j
  exact ⟨coordinateReflection i,coordinateReflection j,rfl,rfl,hQ,hR,hQR,hQI,hM,hI⟩

#print axioms raw_original_full_orthogonal_lie_group
#print axioms raw_full_orthogonal_negative_factor_operations

end CannasHarness.RAW.Chapter21ActualOrthogonalLieGroup
