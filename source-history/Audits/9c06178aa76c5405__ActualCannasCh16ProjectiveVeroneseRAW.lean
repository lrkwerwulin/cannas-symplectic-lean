import CannasHarness.Chapter16ActualProjectiveVeroneseAdaptedCharts

/-! Literal nonlinear projective zero-locus and adapted analytic charts. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped Manifold ContDiff
open CannasHarness.Ch16ProjectiveVeronese
open CannasHarness.Chapter24ActualOrdinaryProjectivePivots
open CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas
open CannasHarness.Chapter24WeightedContinuousNormalization
open CannasHarness.Chapter24WeightedActualProjectivization

local instance (d : ℕ) :
    ChartedSpace (OrdinaryProjectiveModel d) (ActualOrdinaryProjective d) :=
  actualOrdinaryProjectiveChartedSpace d

theorem raw_literal_degree_two_conic :
    IsClosedEmbedding actualProjectiveVeronese ∧
      ContMDiff (𝓘(ℂ,OrdinaryProjectiveModel 1)) (𝓘(ℂ,OrdinaryProjectiveModel 2)) ω
        actualProjectiveVeronese ∧
      ∀ z : NonzeroVector 3,
        complexQuotientMk (ordinaryWeights 3) z ∈ range actualProjectiveVeronese ↔
          z.val 1 ^ 2 = 2 * z.val 0 * z.val 2 := by
  refine ⟨actualProjectiveVeronese_isClosedEmbedding,actualProjectiveVeronese_analytic,fun z => ?_⟩
  rw [actualProjectiveVeronese_range]
  exact actualProjectiveConic_mk z

theorem raw_true_conic_adapted_linear_slice (b : Bool) :
    actualProjectiveConicAdaptedChart b ''
      (actualProjectiveConic ∩ (actualProjectiveConicAdaptedChart b).source) =
        {w : Fin 2 → ℂ | w 1 = 0} :=
  actualProjectiveConicAdaptedChart_linearSlice b

#print axioms raw_literal_degree_two_conic
#print axioms raw_true_conic_adapted_linear_slice
