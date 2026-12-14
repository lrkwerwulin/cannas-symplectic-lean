import CannasHarness.Chapter17ActualKodairaThurstonSingularSquareBoundaries
import CannasHarness.Chapter17ActualKodairaThurstonProperAction

set_option autoImplicit false
set_option warningAsError true

open scoped unitInterval
open CannasHarness.Ch17ActualKodairaThurston

theorem rawKTLiteralSingularChainsBoundarySquaresZero
    (c : FreeAbelianGroup (C(stdSimplex ℝ (Fin 3),ActualKTQuotient))) :
    ktSingularBoundaryOne ActualKTQuotient (ktSingularBoundaryTwo ActualKTQuotient c) = 0 :=
  DFunLike.congr_fun (ktSingularBoundaryOne_comp_two ActualKTQuotient) c

theorem rawKTActualPathConcatenationIsOrdinarySingularBoundary
    {x y z : ActualKTQuotient} (p : Path x y) (q : Path y z) :
    FreeAbelianGroup.of (ktSingularPathEdge p) + FreeAbelianGroup.of (ktSingularPathEdge q) -
      FreeAbelianGroup.of (ktSingularPathEdge (p.trans q)) ∈ (ktSingularBoundaryTwo ActualKTQuotient).range :=
  ⟨FreeAbelianGroup.of (ktSingularConcatTriangle p q),ktSingularConcat_is_actual_boundary p q⟩

theorem rawKTActualFixedSquareIsOrdinarySingularBoundary
    {x y : ActualKTQuotient} (p r : Path x y)
    (H : C(I×I,ActualKTQuotient)) (h0 : ∀ t, H (0,t) = p t) (h1 : ∀ t, H (1,t) = r t)
    (h2 : ∀ s, H (s,0) = x) (h3 : ∀ s, H (s,1) = y) :
    FreeAbelianGroup.of (ktSingularPathEdge r) - FreeAbelianGroup.of (ktSingularPathEdge p) ∈
      (ktSingularBoundaryTwo ActualKTQuotient).range :=
  ⟨_,ktSingularFixedEndpointSquare_is_actual_boundary p r H h0 h1 h2 h3⟩

theorem rawKTActualFirstIntegralSingularQuotientKillsBoundaries
    (c : FreeAbelianGroup (C(stdSimplex ℝ (Fin 3),ActualKTQuotient))) :
    ktSingularHOneClass ActualKTQuotient (ktSingularBoundaryIntoCycles ActualKTQuotient c) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 ⟨c,rfl⟩

theorem rawKTActualPathReversalIsOrdinarySingularBoundary
    {x y : ActualKTQuotient} (p : Path x y) :
    FreeAbelianGroup.of (ktSingularPathEdge p)+FreeAbelianGroup.of (ktSingularPathEdge p.symm) ∈
      (ktSingularBoundaryTwo ActualKTQuotient).range :=
  ⟨_,ktSingularPathReversal_is_actual_boundary p⟩

#print axioms rawKTLiteralSingularChainsBoundarySquaresZero
#print axioms rawKTActualPathConcatenationIsOrdinarySingularBoundary
#print axioms rawKTActualFixedSquareIsOrdinarySingularBoundary
#print axioms rawKTActualFirstIntegralSingularQuotientKillsBoundaries
#print axioms rawKTActualPathReversalIsOrdinarySingularBoundary
