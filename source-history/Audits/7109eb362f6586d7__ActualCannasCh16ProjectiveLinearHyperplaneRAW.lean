import CannasHarness.Chapter16ActualProjectiveLinearHyperplaneNative

/-! Literal check on the genuine finite coordinate quotient; no arbitrary
variety conclusion and no formal Fubini–Study claim at this geometric stage. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped Manifold ContDiff BigOperators ComplexConjugate
open CannasHarness.Ch16ProjectiveLinearHyperplane
open CannasHarness.Chapter24ActualOrdinaryProjectivePivots
open CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas
open CannasHarness.Chapter24WeightedContinuousNormalization
open CannasHarness.Chapter24WeightedActualProjectivization

local instance (d : ℕ) :
    ChartedSpace (OrdinaryProjectiveModel d) (ActualOrdinaryProjective d) :=
  actualOrdinaryProjectiveChartedSpace d

theorem raw_actual_normal_arbitrary_homogeneous_closed_analytic_hyperplane
    {d : ℕ} (c : Fin (d+1+1) → ℂ) (hc : c ≠ 0) :
    IsClosedEmbedding (actualProjectiveLinearHyperplaneInclusion c hc) ∧
    ContMDiff (𝓘(ℂ,OrdinaryProjectiveModel d)) (𝓘(ℂ,OrdinaryProjectiveModel (d+1))) ω
      (actualProjectiveLinearHyperplaneInclusion c hc) ∧
    ∀ z : NonzeroVector (d+1+1),
      complexQuotientMk (ordinaryWeights (d+1+1)) z ∈
          range (actualProjectiveLinearHyperplaneInclusion c hc) ↔
        (∑ j, conj (c j) * z.val j) = 0 := by
  refine ⟨actualProjectiveLinearHyperplane_isClosedEmbedding c hc,
    actualProjectiveLinearHyperplane_analytic c hc,fun z => ?_⟩
  rw [actualProjectiveLinearHyperplane_range c hc]
  exact actualProjectiveHomogeneousZero_mk c z

theorem raw_actual_unitary_adapted_chart_slice {d : ℕ} (c : Fin (d+1+1) → ℂ)
    (hc : c ≠ 0) (i : Fin (d+1)) :
    actualProjectiveNormalAdaptedChart c hc i ''
      (actualProjectiveHomogeneousZero c ∩ (actualProjectiveNormalAdaptedChart c hc i).source) =
      {z : Fin (d+1) → ℂ | z 0 = 0} :=
  actualProjectiveNormalAdaptedChart_hyperplane c hc i

#print axioms raw_actual_normal_arbitrary_homogeneous_closed_analytic_hyperplane
#print axioms raw_actual_unitary_adapted_chart_slice
