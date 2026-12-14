import CannasHarness.Chapter17ActualClosedDiagonalSteinExample

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped ContDiff Manifold
open CannasHarness.Chapter17ActualKahlerGlobal
open CannasHarness.Chapter17ActualEuclideanPotential
open scoped CannasHarness.Chapter17ActualEuclideanPotential

theorem actualCannasEuclideanDiagonalProperKahlerPotentialRAW :
    (∀ s : Set ℝ, IsCompact s → IsCompact (euclideanDiagonalPotential.val ⁻¹' s)) ∧
    (∀ p : Diagonal, euclideanDiagonalPotential.val p = 2 * Complex.normSq (p.val 0)) ∧
    (∀ (p : Diagonal) (u v : ℂ), euclideanDiagonalKahler.omega p u v =
      2 * (u.re*v.im - u.im*v.re)) ∧
    cxKahlerIsGlobalPotential euclideanDiagonalKahler euclideanDiagonalPotential :=
  ⟨euclidean_diagonal_original_global_proper_potential.1,euclidean_diagonal_potential_literal,
    euclidean_diagonal_kahler_real_slots,euclidean_diagonal_original_global_proper_potential.2⟩

#print axioms actualCannasEuclideanDiagonalProperKahlerPotentialRAW
#print axioms CannasHarness.Chapter17ActualEuclideanPotential.euclidean_native_global_potential
#print axioms CannasHarness.Chapter17ActualEuclideanPotential.euclidean_diagonal_actual_analytic_inclusion
#print axioms CannasHarness.Chapter17ActualEuclideanPotential.euclidean_diagonal_actual_complex_inclusion_derivative
