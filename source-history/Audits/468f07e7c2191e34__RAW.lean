import CannasHarness.HW23ActualFreeCircleOrbitAtlas

/-! Independent exact check of native quotient atlas and genuine
smooth phase changes in the original free stock circle action. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology TopologicalSpace Manifold
open scoped ContDiff Manifold
open CannasHarness.HW23

theorem actual_free_circle_native_quotient_and_phase_atlas_RAW
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [MulAction Circle M]
    (act : ContMDiff ((𝓘(ℝ,EuclideanSpace ℝ (Fin 1))).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun z : Circle × M => z.1 • z.2))
    (free : ∀ (p : M) (a : Circle), a • p = p → a = 1)
    {p r t : M}
    (V : ActualStockFreeCircleWindow (E:=E) p)
    (W : ActualStockFreeCircleWindow (E:=E) r)
    (Z : ActualStockFreeCircleWindow (E:=E) t) :
    letI : ContinuousSMul Circle M := ⟨act.continuous⟩
    letI := hw23ActualFreeCircleOrbitChartedSpace act free
    IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))) ∞
      (Quotient (MulAction.orbitRel Circle M)) ∧
    (∀ x : V.overlap W, ∀ g : Circle,
      (W.product (g*V.gauge W x,V.transition W x)).val = (V.product (g,x.val)).val) ∧
    (∀ (x : V.overlap W) (hx : x.val ∈ V.overlap Z),
      ∃ hy : V.transition W x ∈ W.overlap Z,
        V.gauge Z ⟨x.val,hx⟩ = V.gauge W x * W.gauge Z ⟨V.transition W x,hy⟩) := by
  letI : ContinuousSMul Circle M := ⟨act.continuous⟩
  exact ⟨hw23ActualFreeCircleOrbitIsManifold act free,V.product_transition W,V.gauge_cocycle W Z⟩

#print axioms actual_free_circle_native_quotient_and_phase_atlas_RAW
