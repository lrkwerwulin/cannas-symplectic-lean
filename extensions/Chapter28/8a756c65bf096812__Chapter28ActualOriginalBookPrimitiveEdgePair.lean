import CannasHarness.Chapter28ActualCommonLatticeOppositeEdge
import CannasHarness.Chapter28ActualIntegralMomentBaseChartJets
import CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
import CannasHarness.Chapter28ActualExposedNeighborsOfFiniteHull

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter28ActualOriginalBookPrimitiveEdgePair
open CannasHarness.Chapter28ActualVertexMonotoneGraph
open CannasHarness.Chapter28ActualWholeEdgeReciprocalGerms
open CannasHarness.Chapter28ActualExposedNeighborsOfFiniteHull
open CannasHarness.Chapter28ActualCommonLatticeOppositeEdge
open CannasHarness.Chapter28ActualIntegralMomentBaseChartJets
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice

def ActualBookPrimitiveEdgeLatticeVector {n : ℕ} (z : Fin n → ℤ) : Prop :=
  ∀ (k : ℤ) (v : Fin n → ℤ), z = k • v → IsUnit k

private theorem bookBasisColumn_primitive {n : ℕ} {ι : Type*} (B : Module.Basis ι ℤ (Fin n → ℤ)) (i : ι) :
    ActualBookPrimitiveEdgeLatticeVector (B i) := by
  classical
  intro k v h
  have hOwn : B.coord i (B i) = 1 := by simp [Module.Basis.coord_apply]
  have hRead := congrArg (B.coord i) h
  rw [hOwn,map_smul,smul_eq_mul] at hRead
  exact IsUnit.of_mul_eq_one (B.coord i v) hRead.symm

variable {n : ℕ} {M ι κ : Type*} [MulAction (ActualBookUnitTorus n) M] [Fintype ι] [Fintype κ]

/-- Same physically exposed original edge, two supplied true
integral moment-base germs, and one actual unit-period dual lattice.
The equal positive coefficient multiplies the two genuine affine
chart derivatives. These derivatives are not the differential
of the original moment map at a fixed point. -/
theorem actualOriginalBookExposedEdgeCharts_primitive_match
    (μ : M → ActualBookUnitMoment n)
    (hInv : ∀ g : ActualBookUnitTorus n, ∀ x : M, μ (g • x) = μ x)
    (hC : Convex ℝ (range μ)) (p q : M)
    (hE : ActualExposedWholeEdge (range μ) (μ p) (μ q))
    (P : ActualIntegralMomentBaseMark (actualBookUnitDualLatticeEmbedding n) (range μ) (μ p) ι)
    (Q : ActualIntegralMomentBaseMark (actualBookUnitDualLatticeEmbedding n) (range μ) (μ q) κ) :
    (∀ g : ActualBookUnitTorus n, μ (g • p) = μ p ∧ μ (g • q) = μ q) ∧
    ∃ (i : ι) (j : κ) (s : ℝ), 0 < s ∧
      μ q = μ p+s • (fderiv ℝ (actualMomentBaseAffineChart (μ p) P.physicalFrame) 0
        (Pi.basisFun ℝ ι i)) ∧
      μ p = μ q+s • (fderiv ℝ (actualMomentBaseAffineChart (μ q) Q.physicalFrame) 0
        (Pi.basisFun ℝ κ j)) ∧
      Q.integerFrame j = -P.integerFrame i ∧
      ActualBookPrimitiveEdgeLatticeVector (P.integerFrame i) ∧
      ActualBookPrimitiveEdgeLatticeVector (Q.integerFrame j) := by
  classical
  obtain ⟨i,⟨s,hs,hP⟩,_⟩ := actualExposedWholeEdge_unique_reverse_axis hC
    (actualExposedWholeEdge_symm hE) P.physicalFrame P.literalGerm
  obtain ⟨j,⟨t,ht,hQ⟩,_⟩ := actualExposedWholeEdge_unique_reverse_axis hC
    hE Q.physicalFrame Q.literalGerm
  have hD₀ : μ q-μ p = s • P.physicalFrame i := by rw [hP]; abel
  have hD₁ : μ p-μ q = t • Q.physicalFrame j := by rw [hQ]; abel
  have he : s • P.physicalFrame i = -(t • Q.physicalFrame j) := by
    rw [← hD₀,← hD₁]
    abel
  obtain ⟨hLength,hDirection⟩ := opposite_actual_integral_edge_axes_equal_length_and_negated
    (actualBookUnitDualLatticeEmbedding n) (actualBookUnitDualLatticeEmbedding_injective n)
    P.integerFrame Q.integerFrame P.physicalFrame Q.physicalFrame
    P.physical_axes Q.physical_axes i j s t hs ht he
  refine ⟨fun g => ⟨hInv g p,hInv g q⟩,i,j,s,hs,?_,?_,hDirection,bookBasisColumn_primitive P.integerFrame i,
    bookBasisColumn_primitive Q.integerFrame j⟩
  · rw [actualIntegralMomentBaseMark_derivative_carries_lattice_axis P i,P.physical_axes i]
    exact hP
  · rw [actualIntegralMomentBaseMark_derivative_carries_lattice_axis Q j,Q.physical_axes j,hLength]
    exact hQ

#print axioms actualOriginalBookExposedEdgeCharts_primitive_match
end CannasHarness.Chapter28ActualOriginalBookPrimitiveEdgePair
