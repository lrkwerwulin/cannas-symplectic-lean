import CannasHarness.Chapter28ActualPrimitiveStockCircleLine

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open scoped BigOperators
namespace RawActualPrimitiveStockCircleLine
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualPrimitiveStockCircleLine

private def actualSignedPrimitive : Fin 2→ℤ := fun i↦if i=0 then -2 else 3

/-- The non-coordinate (-2,3) primitive has true integer returns,
using the literal Bézout row (1,1) in the original integer lattice. -/
theorem raw_signed_mixed_row_has_exact_clock_returns (t:ℝ) :
    actualTorusPeriodization (t•realIntegerLatticePoint actualSignedPrimitive)=1 ↔
    ∃n:ℤ,t=(n:ℝ) := by
  apply actualStockIntegerCircle_returns_exact_integers_of_int_readout actualSignedPrimitive
    (1:Fin 2→ℤ) _ t
  norm_num [Fin.sum_univ_two,actualSignedPrimitive]

private def actualEvenNonprimitive : Fin 2→ℤ := fun i↦if i=0 then 2 else 4

/-- Actual nonprimitive negative calibration: this different
integer direction already returns at the noninteger half-time. -/
theorem raw_nonprimitive_has_half_turn_return :
    actualTorusPeriodization ((1/2:ℝ)•realIntegerLatticePoint actualEvenNonprimitive)=1 := by
  let z : Fin 2→ℤ := fun i↦if i=0 then 1 else 2
  have e : (1/2:ℝ)•realIntegerLatticePoint actualEvenNonprimitive=realIntegerLatticePoint z := by
    funext i
    fin_cases i <;> norm_num [realIntegerLatticePoint,actualEvenNonprimitive,z]
  rw [e,actualTorusPeriodization_integer]

end RawActualPrimitiveStockCircleLine
#print axioms CannasHarness.Chapter28ActualPrimitiveStockCircleLine.actualStockScalarPeriodLine_surjective
#print axioms CannasHarness.Chapter28ActualPrimitiveStockCircleLine.actualStockIntegerCircle_range_eq_periodized_line
#print axioms CannasHarness.Chapter28ActualPrimitiveStockCircleLine.actualStockIntegerCircle_injective_of_int_readout
#print axioms CannasHarness.Chapter28ActualPrimitiveStockCircleLine.actualBasisColumn_has_int_readout
#print axioms CannasHarness.Chapter28ActualPrimitiveStockCircleLine.actualStockBasisCircle_isClosedEmbedding
#print axioms CannasHarness.Chapter28ActualPrimitiveStockCircleLine.actualStockIntegerCircle_returns_exact_integers_of_int_readout
#print axioms CannasHarness.Chapter28ActualPrimitiveStockCircleLine.actualStockBasisCircle_returns_exact_integers
#print axioms RawActualPrimitiveStockCircleLine.raw_signed_mixed_row_has_exact_clock_returns
#print axioms RawActualPrimitiveStockCircleLine.raw_nonprimitive_has_half_turn_return
