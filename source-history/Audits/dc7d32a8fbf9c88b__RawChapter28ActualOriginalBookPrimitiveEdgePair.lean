import CannasHarness.Chapter28ActualOriginalBookPrimitiveEdgePair

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open CannasHarness.Chapter28ActualVertexMonotoneGraph
open CannasHarness.Chapter28ActualIntegralMomentBaseChartJets
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualOriginalBookPrimitiveEdgePair

theorem raw_book_covectors_lattice_is_integral_on_actual_unit_returns (n : ℕ) :
    range (actualBookUnitDualLatticeEmbedding n) =
      {ℓ : (Fin n → ℝ) →L[ℝ] ℝ |
        ∀ v : Fin n → ℝ, actualBookUnitTimeParameter n v = 1 → ∃ k : ℤ, ℓ v = (k : ℝ)} :=
  actualBookUnitDualLatticeEmbedding_range n

theorem raw_actual_exposed_edge_opposite_primitive_values_and_native_affine_jets
    {n : ℕ} {M ι κ : Type*} [MulAction (ActualBookUnitTorus n) M] [Fintype ι] [Fintype κ]
    (μ : M → ActualBookUnitMoment n)
    (hInv : ∀ g : ActualBookUnitTorus n, ∀ x : M, μ (g • x) = μ x)
    (hC : Convex ℝ (range μ)) (p q : M)
    (hEdge : ActualExposedWholeEdge (range μ) (μ p) (μ q))
    (P : ActualIntegralMomentBaseMark (actualBookUnitDualLatticeEmbedding n) (range μ) (μ p) ι)
    (Q : ActualIntegralMomentBaseMark (actualBookUnitDualLatticeEmbedding n) (range μ) (μ q) κ) :
    ∃ (i : ι) (j : κ) (s : ℝ), 0 < s ∧
      Q.integerFrame j = -P.integerFrame i ∧
      ((fderiv ℝ (actualMomentBaseAffineChart (μ p) P.physicalFrame) 0)
        (Pi.basisFun ℝ ι i)) ∈ actualBookUnitPeriodDualLattice n ∧
      ((fderiv ℝ (actualMomentBaseAffineChart (μ q) Q.physicalFrame) 0)
        (Pi.basisFun ℝ κ j)) ∈ actualBookUnitPeriodDualLattice n ∧
      μ q = μ p+s • (fderiv ℝ (actualMomentBaseAffineChart (μ p) P.physicalFrame) 0
        (Pi.basisFun ℝ ι i)) ∧
      μ p = μ q+s • (fderiv ℝ (actualMomentBaseAffineChart (μ q) Q.physicalFrame) 0
        (Pi.basisFun ℝ κ j)) := by
  obtain ⟨_,i,j,s,hs,hP,hQ,hOpp,_,_⟩ :=
    actualOriginalBookExposedEdgeCharts_primitive_match μ hInv hC p q hEdge P Q
  refine ⟨i,j,s,hs,hOpp,?_,?_,hP,hQ⟩
  · rw [actualIntegralMomentBaseMark_derivative_carries_lattice_axis P i,
      ← actualBookUnitDualLatticeEmbedding_range]
    exact mem_range_self _
  · rw [actualIntegralMomentBaseMark_derivative_carries_lattice_axis Q j,
      ← actualBookUnitDualLatticeEmbedding_range]
    exact mem_range_self _

theorem raw_half_covector_outside_literal_book_unit_dual :
    ((1/2:ℝ) • (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1))) ∉
      actualBookUnitPeriodDualLattice 1 := by
  intro h
  let v : Fin 1 → ℝ := fun _ => 1
  have hRet : actualBookUnitTimeParameter 1 v = 1 := by
    apply (actualBookUnitTimeParameter_eq_one_iff 1 v).mpr
    refine ⟨fun _ => 1,?_⟩
    ext i
    simp [v,actualBookIntegralLieEmbedding_apply]
  obtain ⟨k,hk⟩ := h v hRet
  have h : (1/2:ℝ) = (k:ℝ) := by
    simpa only [smul_apply,ContinuousLinearMap.proj_apply,v,smul_eq_mul,mul_one]
      using hk
  have hh : (2:ℤ)*k = 1 := by
    exact_mod_cast (show (2:ℝ)*(k:ℝ)=1 by linarith)
  omega

#print axioms raw_book_covectors_lattice_is_integral_on_actual_unit_returns
#print axioms raw_actual_exposed_edge_opposite_primitive_values_and_native_affine_jets
#print axioms raw_half_covector_outside_literal_book_unit_dual
