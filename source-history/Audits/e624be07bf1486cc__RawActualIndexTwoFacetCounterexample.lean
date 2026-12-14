import CannasHarness.Chapter29ActualIndexTwoFacetNonfreeZero

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped BigOperators
namespace RawActualIndexTwoFacetCounterexample
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualIndexTwoFacetTriangle
open CannasHarness.Chapter29ActualIndexTwoFacetRealIndependence
open CannasHarness.Chapter29ActualIndexTwoFacetNonfreeZero

local notation "A" => trianglePresentation
local notation "Kernel" => (facetPhaseNormal A).ker

theorem raw_compact_original_primitive_triangle :
    ∃ A₀ : ActualPrimitiveFacetPresentation (Fin 2) (Fin 3) triangleCarrier,
      IsCompact triangleCarrier ∧ FacetVertexActiveIndependent A₀ :=
  ⟨A,triangleCarrier_compact,triangle_true_vertices_real_independent⟩

theorem raw_exact_active_rows_determinant :
    triangleRows 0 0 * triangleRows 2 1 - triangleRows 0 1 * triangleRows 2 0 = -2 := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [triangleRows,tripleFn,pairFn,h20,h21]

theorem raw_literal_zero_graph_at_half_height :
    facetFeasibleCovectorGraph A triangleZeroCoordinates (trianglePoint 0 (1/2)) :=
  triangleIndexTwo_exact_physical_graph

theorem raw_two_collapsed_coordinates_of_actual_original_zero :
    triangleActualZero.val (triangleLabelEquiv 0) = 0 ∧
      triangleActualZero.val (triangleLabelEquiv 1) = 1 ∧
      triangleActualZero.val (triangleLabelEquiv 2) = 0 := ⟨rfl,rfl,rfl⟩

theorem raw_literal_original_monomial_kernel_nontrivial :
    ∃ g : Kernel, g ≠ 1 ∧ facetLevelRotation A g.val triangleActualZero = triangleActualZero :=
  ⟨triangleActualKernelPhase,triangleActualKernelPhase_ne_one,triangleActualKernelPhase_fixes_zero⟩

theorem raw_real_vertex_independence_does_not_force_original_freeness :
    letI := facetKernelAction A
    IsCompact triangleCarrier ∧ FacetVertexActiveIndependent A ∧ ¬ IsCancelSMul Kernel (facetLevel A) :=
  triangle_real_independent_but_not_free

#print axioms raw_compact_original_primitive_triangle
#print axioms raw_exact_active_rows_determinant
#print axioms raw_literal_zero_graph_at_half_height
#print axioms raw_two_collapsed_coordinates_of_actual_original_zero
#print axioms raw_literal_original_monomial_kernel_nontrivial
#print axioms raw_real_vertex_independence_does_not_force_original_freeness
end RawActualIndexTwoFacetCounterexample
