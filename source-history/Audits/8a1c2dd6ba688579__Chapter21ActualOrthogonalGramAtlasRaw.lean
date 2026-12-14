import CannasHarness.Chapter21ActualOrthogonalGramAtlas

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set Topology Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold

namespace CannasHarness.RAW.Chapter21ActualOrthogonalGramAtlas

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

theorem raw_full_orthogonal_native_manifold :
    IsManifold I ∞ O ∧ T2Space O ∧ SecondCountableTopology O ∧
    (∀ Q : O, chartAt K Q = actualOrthogonalGramChart Q) ∧
    ContMDiff I J ∞ ((↑) : O → M) ∧
    (∀ (Q : O) (X : K), mfderiv I J ((↑) : O → M) Q X = Q.val * X.val) :=
  ⟨nativeOrthogonal_isManifold,nativeOrthogonal_hausdorff,nativeOrthogonal_secondCountable,
    nativeOrthogonal_chartAt,nativeOrthogonal_inclusion_smooth,nativeOrthogonal_inclusion_mfderiv_apply⟩

theorem raw_actual_negative_sheet_is_in_full_native_atlas (i : ι) :
    ∃ Q : O, Q.val = diagonal (fun j => if j = i then (-1 : ℝ) else 1) ∧
      Q.val.det = -1 ∧ Q ∈ (chartAt K Q).source ∧
      (∀ A : O, A ∈ (chartAt K Q).source → A.val.det = -1) ∧
      Function.Injective (mfderiv I J ((↑) : O → M) Q) := by
  obtain ⟨hd,hQ,hA⟩ := nativeOrthogonal_reflection_chart i
  exact ⟨coordinateReflection i,rfl,hd,hQ,hA,
    nativeOrthogonal_inclusion_mfderiv_injective (coordinateReflection i)⟩

#print axioms raw_full_orthogonal_native_manifold
#print axioms raw_actual_negative_sheet_is_in_full_native_atlas

end CannasHarness.RAW.Chapter21ActualOrthogonalGramAtlas
