import CannasHarness.Chapter16ActualRegularProjectiveHypersurfaceAtlas

/-! Native analytic gluing on the exact original zero subtype, conditional
only on the explicitly stated affine regularity of one equation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function TopologicalSpace Topology ChartedSpace
open scoped Manifold ContDiff Topology
open CannasHarness.Ch16RegularProjectiveHypersurface
  CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas
  CannasHarness.Chapter24ActualOrdinaryProjectivePivots
local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel
local notation "C" => ordinaryStdChart
@[reducible] local instance instRawActualRegularProjectiveAnalyticAtlasAmbient (d : ℕ) :
    ChartedSpace (V d) (Q d) := actualOrdinaryProjectiveChartedSpace d

theorem raw_actual_projective_zero_subtype_literal_atlas_and_inclusion
    {n k : ℕ} (P : ActualHomogeneousPolynomial (n+2) k)
    (h : ∀ x : ↥(actualHomogeneousProjectiveZero P), ∃ (i : Fin (n+2)) (j : Fin (n+1)),
      x.val ∈ (C i).source ∧
      fderiv ℂ (actualHomogeneousDehomogenize P i) (C i x.val) (Pi.single j (1 : ℂ)) ≠ 0) :
    letI := actualRegularProjectiveZeroChartedSpace P h
    IsManifold (𝓘(ℂ,V n)) ω ↥(actualHomogeneousProjectiveZero P) ∧
      (atlas (V n) ↥(actualHomogeneousProjectiveZero P) = Set.range (actualRegularProjectiveZeroChartAt P h)) ∧
      (∀ x : ↥(actualHomogeneousProjectiveZero P),
        chartAt (V n) x = (actualRegularProjectiveZeroWindowAt P h x).localZeroSubtypeChart x.property) ∧
      ContMDiff (𝓘(ℂ,V n)) (𝓘(ℂ,V (n+1))) ω
        (Subtype.val : ↥(actualHomogeneousProjectiveZero P) → Q (n+1)) :=
  ⟨actualRegularProjectiveZero_isManifold P h,rfl,fun _ => rfl,
    actualRegularProjectiveZero_inclusion_analytic P h⟩

theorem raw_actual_projective_stock_chart_transition_analytic
    {n k : ℕ} (P : ActualHomogeneousPolynomial (n+2) k)
    (h : ActualProjectiveZeroEverywhereAffineRegular P)
    (x y : ↥(actualHomogeneousProjectiveZero P)) :
    letI := actualRegularProjectiveZeroChartedSpace P h
    ((chartAt (V n) x).symm.trans (chartAt (V n) y)) ∈ contDiffGroupoid ω (𝓘(ℂ,V n)) :=
  (actualRegularProjectiveZeroWindowAt P h x).localZeroSubtypeStockTransition_mem_analyticGroupoid
    (actualRegularProjectiveZeroWindowAt P h y) x.property y.property

#print axioms raw_actual_projective_zero_subtype_literal_atlas_and_inclusion
#print axioms raw_actual_projective_stock_chart_transition_analytic
