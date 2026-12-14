import CannasHarness.HW23ActualFreeCirclePrincipalAtlas

/-! Independent entry point: a free smooth original action, no ambient
Hamiltonian or supplied smooth structure on its orbit quotient. Check
the exact smooth principal local product and quotient projection. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 18000
noncomputable section
open Set Topology TopologicalSpace Manifold
open scoped ContDiff Manifold
open CannasHarness.HW23

theorem actual_free_circle_original_orbit_principal_product_RAW
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SecondCountableTopology M] [MulAction Circle M]
    (act : ContMDiff ((𝓘(ℝ,EuclideanSpace ℝ (Fin 1))).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun z : Circle × M => z.1 • z.2))
    (free : ∀ (p : M) (a : Circle), a • p = p → a = 1)
    (x : Quotient (MulAction.orbitRel Circle M)) :
    let Q := Quotient (MulAction.orbitRel Circle M)
    let B := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
    letI : ContinuousSMul Circle M := ⟨act.continuous⟩
    letI := hw23ActualFreeCircleOrbitChartedSpace act free
    let q : M → Q := Quotient.mk (MulAction.orbitRel Circle M)
    T2Space Q ∧ SecondCountableTopology Q ∧ IsManifold 𝓘(ℝ,B) ∞ Q ∧
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,B) ∞ q ∧
      ∃ (U : Opens Q) (V : Opens M), x ∈ U ∧ (V : Set M) = q ⁻¹' U ∧
        ∃ L : Diffeomorph ((𝓘(ℝ,EuclideanSpace ℝ (Fin 1))).prod 𝓘(ℝ,B))
          𝓘(ℝ,E) (Circle × U) V ∞,
          (∀ a (y : U), q (L (a,y)).val = y.val) ∧
          (∀ a b (y : U), (L (a*b,y)).val = a • (L (b,y)).val) := by
  dsimp only
  letI : ContinuousSMul Circle M := ⟨act.continuous⟩
  letI := hw23ActualFreeCircleOrbitChartedSpace act free
  letI := hw23ActualFreeCircleOrbitIsManifold act free
  refine ⟨hw23CircleOrbitHausdorff,hw23CircleOrbitSecondCountable,inferInstance,
    hw23ActualCircleOrbitProjectionSmooth act free,?_⟩
  obtain ⟨⟨p,W⟩,hx⟩ := hw23ActualCircleCover act free x
  have hm : x ∈ W.orbitOpen := by
    change x ∈ range W.orbitAnchor
    rwa [W.quotientChart_source] at hx
  have hw : W.quotientChart ∈ atlas (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)))
      (Quotient (MulAction.orbitRel Circle M)) := by
    change W.quotientChart ∈ range (fun U : Σ p : M, ActualStockFreeCircleWindow (E:=E) p => U.2.quotientChart)
    exact ⟨⟨p,W⟩,rfl⟩
  exact ⟨W.orbitOpen,W.target,hm,W.target_exact_preimage,W.principalProduct hw,
    W.principalProduct_base hw,W.principalProduct_equivariant hw⟩

#print axioms actual_free_circle_original_orbit_principal_product_RAW
