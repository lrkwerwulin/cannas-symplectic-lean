import CannasHarness.HW23ActualBookMovingProjectedCoefficients

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open Set Function Topology Manifold Bundle TopologicalSpace ExteriorAlgebra Polynomial
open scoped Manifold ContDiff TensorProduct
namespace CannasHarness.HW23
open Smooth
open scoped CannasHarness.HW23
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [MulAction Circle M]
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
local notation "IM" => 𝓘(ℝ,E)
local notation "Cartan" => equivariant IM M
local notation "OpenM[" act "]" => hw23ActualBookMovingOpen act
local notation "TimeU[" act "]" => hw23StockCircle_time_smooth (hw23ActualBookMoving_action_smooth act)
local notation "Ins[" act "]" => actualCartanContraction (OpenM[act]) (TimeU[act])
local notation "Der[" act "]" => actualCartanOrdinary (OpenM[act]) (TimeU[act])

theorem raw_book_moving_arbitrary_original_cartan_literal_diagonal
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (q : Cartan) (hq : actualCartanDifferential M (hw23StockCircle_time_smooth h) q = 0)
    (k i : ℕ) (hi : i < k) :
    let R := hw23ActualBookMovingRestrictForms h
    (Der[h]) (R (hw23ActualFormGrade (2*i) (hw23ActualCoeffWith (k-i) Complex.reLm q))) =
      (Ins[h]) (R (hw23ActualFormGrade (2*(i+1)) (hw23ActualCoeffWith (k-(i+1)) Complex.reLm q))) :=
  hw23ActualBookMovingProjectedCoefficient_recurrence h Complex.reLm q k i hi hq

omit [FiniteDimensional ℝ E] in
theorem raw_book_moving_arbitrary_imaginary_top_at_zero_exponent
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (q : Cartan) (k : ℕ) :
    hw23ActualBookMovingProjectedCoefficient h Complex.imLm q k k =
      hw23ActualBookMovingRestrictForms h (hw23ActualFormGrade (2*k) (hw23ActualCoeffWith 0 Complex.imLm q)) :=
  hw23ActualBookMovingProjectedCoefficient_top h Complex.imLm q k

#print axioms raw_book_moving_arbitrary_original_cartan_literal_diagonal
#print axioms raw_book_moving_arbitrary_imaginary_top_at_zero_exponent
end CannasHarness.HW23
