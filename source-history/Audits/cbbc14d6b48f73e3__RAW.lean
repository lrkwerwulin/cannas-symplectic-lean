import CannasHarness.Chapter17ActualKahlerSplitHermitian

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function
open scoped ContDiff Manifold ComplexConjugate
open scoped CannasHarness.Ch17ActualKahlerProduct
open CannasHarness.Ch17ActualKahlerProduct

namespace CannasHarness.Raw.Ch17ActualKahlerProduct

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]

local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IP" => 𝓘(ℝ,E × F)

omit [CompleteSpace E] [CompleteSpace F] in
theorem literal_product_has_actual_analytic_overlaps
    (A : NativeKahlerTensor E M) (B : NativeKahlerTensor F N) (p q : M × N) :
    (chartAt (E × F) p).symm.trans (chartAt (E × F) q) =
      ((chartAt E p.1).symm.trans (chartAt E q.1)).prod
        ((chartAt F p.2).symm.trans (chartAt F q.2)) ∧
    ContDiffOn ℂ ω ((chartAt (E × F) p).symm.trans (chartAt (E × F) q))
      ((chartAt (E × F) p).symm.trans (chartAt (E × F) q)).source := by
  letI : IsManifold 𝓘(ℂ,E) ω M := A.complexAtlas
  letI : IsManifold 𝓘(ℂ,F) ω N := B.complexAtlas
  exact ⟨nativeProductChartTransition p q,nativeProductChartTransition_analytic p q⟩

theorem literal_product_complex_structure_descends
    (A : NativeKahlerTensor E M) (B : NativeKahlerTensor F N)
    (c : OpenPartialHomeomorph (M × N) (E × F)) (hc : c ∈ atlas (E × F) (M × N))
    (p : M × N) (hp : p ∈ c.source) (u : TangentSpace IP p) :
    (mfderiv IP IP c p : E × F →L[ℝ] E × F)
      (tangentJ p u) = Complex.I • (show E × F from (mfderiv IP IP c p : E × F →L[ℝ] E × F) u) := by
  letI : IsManifold 𝓘(ℂ,E) ω M := A.complexAtlas
  letI : IsManifold 𝓘(ℂ,F) ω N := B.complexAtlas
  exact nativeProductJ_actual_chart hc hp u

theorem literal_product_form_is_two_genuine_pullbacks
    (A : NativeKahlerTensor E M) (B : NativeKahlerTensor F N) (p : M × N) (u v : E × F) :
    let D₁ : E × F →L[ℝ] E := mfderiv IP IE (@Prod.fst M N) p
    let D₂ : E × F →L[ℝ] F := mfderiv IP IF (@Prod.snd M N) p
    (nativeProductKahler A B).omega p u v =
      A.omega p.1 (D₁ u) (D₁ v) + B.omega p.2 (D₂ u) (D₂ v) := rfl

theorem literal_product_closed_and_non_degenerate
    (A : NativeKahlerTensor E M) (B : NativeKahlerTensor F N) :
    let P := nativeProductKahler A B
    IsManifold 𝓘(ℂ,E × F) ω (M × N) ∧
    (∀ a, ContDiffOn ℝ ∞ (nativeChartPairing P.omega a) (chartAt (E × F) a).target) ∧
    (∀ a x, x ∈ (chartAt (E × F) a).target →
      ∀ u v w, chartCyclicExterior (nativeChartPairing P.omega a) x u v w = 0) ∧
    ∀ p (u : TangentSpace IP p), (∀ v, P.omega p u v = 0) → u = 0 := by
  let P := nativeProductKahler A B
  exact ⟨P.complexAtlas,P.smooth,P.closed,P.nondegenerate⟩

theorem literal_product_hermitian_metric_is_positive_and_smooth
    (A : NativeKahlerTensor E M) (B : NativeKahlerTensor F N) (p : M × N)
    (u : TangentSpace IP p) (hu : u ≠ 0) :
    let K := nativeProductKahler A B
    0 < (K.hermitian p u u).re ∧
      ∀ a, ContDiffOn ℝ ∞ (nativeChartPairing K.gram a) (chartAt (E × F) a).target := by
  let K := nativeProductKahler A B
  exact ⟨K.gram_positive p u hu,K.gram_smooth⟩

theorem literal_product_hermitian_is_split
    (A : NativeKahlerTensor E M) (B : NativeKahlerTensor F N)
    (p : M × N) (u v : E × F) :
    (nativeProductKahler A B).hermitian p u v =
      A.hermitian p.1 u.1 v.1 + B.hermitian p.2 u.2 v.2 ∧
    conj ((nativeProductKahler A B).hermitian p v u) =
      (nativeProductKahler A B).hermitian p u v :=
  ⟨nativeProductKahler_hermitian_exact A B p u v,(nativeProductKahler A B).hermitian_conj p u v⟩

#print axioms literal_product_has_actual_analytic_overlaps
#print axioms literal_product_complex_structure_descends
#print axioms literal_product_form_is_two_genuine_pullbacks
#print axioms literal_product_closed_and_non_degenerate
#print axioms literal_product_hermitian_metric_is_positive_and_smooth
#print axioms literal_product_hermitian_is_split

end CannasHarness.Raw.Ch17ActualKahlerProduct
