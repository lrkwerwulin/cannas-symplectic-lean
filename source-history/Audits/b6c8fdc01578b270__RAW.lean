import CannasHarness.Chapter17ActualKodairaThurstonSingularHOneComparison

set_option autoImplicit false
set_option warningAsError true

open scoped unitInterval
open CannasHarness.Ch17ActualKodairaThurston

theorem rawKTActualSingularTriangleHasZeroIntegralWinding
    (s : KTSingularRepresentatives)
    (smp : C(stdSimplex ℝ (Fin 3),ActualKTQuotient)) :
    ktSingularWindingOnChain s (ktSingularBoundaryTwo ActualKTQuotient (FreeAbelianGroup.of smp)) = 0 :=
  DFunLike.congr_fun (ktSingularWinding_kills_actual_boundary s) (FreeAbelianGroup.of smp)

theorem rawKTActualSingularHOneBasedLoopWinding
    (s : KTSingularRepresentatives) {q : ActualKTQuotient} (p : Path q q) :
    ktActualLiteralSingularHOneEquiv s q (ktSingularLoopCycleClass p) =
      (deckReadout (ktBasedLoopLabel (s.rep q) (s.projection q) p)).toAdd :=
  ktSingularHOneWinding_loop s p

theorem rawKTActualIntegralSingularCycleQuotientIso
    (s : KTSingularRepresentatives) (q : ActualKTQuotient) :
    Nonempty (KTSingularCyclesOne ActualKTQuotient ⧸
      (ktSingularBoundaryIntoCycles ActualKTQuotient).range ≃+ (ℤ× ℤ× ℤ)) :=
  ⟨ktActualLiteralSingularHOneEquiv s q⟩

theorem rawKTActualIntegralSingularFirstRankThree :
    Module.finrank ℤ (KTSingularCyclesOne ActualKTQuotient ⧸
      (ktSingularBoundaryIntoCycles ActualKTQuotient).range) = 3 :=
  ktActualLiteralSingularHOne_rank_three

theorem rawKTActualPiOneAbelianizationHurewiczEdge
    (s : KTSingularRepresentatives) {q : ActualKTQuotient} (p : Path q q) :
    ktActualLoopAbelianizationToLiteralSingularHOne s q
      (Additive.ofMul (Abelianization.of (ktActualLoopClass p))) =
    ktSingularHOneClass ActualKTQuotient (ktSingularLoopCycle p) :=
  ktActualLoopAbelianizationToLiteralSingularHOne_loop s p

#print axioms rawKTActualSingularTriangleHasZeroIntegralWinding
#print axioms rawKTActualSingularHOneBasedLoopWinding
#print axioms rawKTActualIntegralSingularCycleQuotientIso
#print axioms rawKTActualIntegralSingularFirstRankThree
#print axioms rawKTActualPiOneAbelianizationHurewiczEdge
