import CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas

/-! Audit the actual n-dimensional complex-analytic atlas on the unchanged quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
open scoped Manifold ContDiff
namespace CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas.Raw

open Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization
  Chapter24WeightedFiniteCoordinateChart Chapter24ActualOrdinaryProjectivePivots

theorem raw_actual_ordinary_projective_atlas (n : ℕ) :
    letI := actualOrdinaryProjectiveChartedSpace n
    IsManifold (𝓘(ℂ,Fin n → ℂ)) ω (ComplexProjectiveQuotient (fun _ : Fin (n + 1) ↦ 1)) ∧
    (∀ i : Fin (n + 1), ordinaryStdChart i ∈
      atlas (Fin n → ℂ) (ComplexProjectiveQuotient (fun _ : Fin (n + 1) ↦ 1))) ∧
    (∀ (i : Fin (n + 1)) (z : NonzeroVector (n + 1)), z.val i ≠ 0 → ∀ k : Fin n,
      ordinaryStdChart i (complexQuotientMk (fun _ : Fin (n + 1) ↦ 1) z) k =
        z.val (i.succAbove k) / z.val i) := by
  letI := actualOrdinaryProjectiveChartedSpace n
  exact ⟨actualOrdinaryProjective_isManifold n,fun i ↦ mem_range_self i,
    fun i z hz k ↦ ordinaryStdChart_mk i z hz k⟩

#print axioms raw_actual_ordinary_projective_atlas
end CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas.Raw
