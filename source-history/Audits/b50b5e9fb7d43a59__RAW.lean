import CannasHarness.Chapter17ActualKodairaThurstonSingularPeriodComparison

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 125000

open scoped unitInterval
open CannasHarness.Ch17ActualKodairaThurston

theorem rawKTRealPeriodAnyContinuousEdgeLift
    (s : KTSingularRepresentatives) (α : KTClosedChartwiseOneForm)
    (e : C(stdSimplex ℝ (Fin 2),ActualKTQuotient)) (F : C(stdSimplex ℝ (Fin 2),Phase))
    (hF : ∀ x, ktProjection (F x) = e x) :
    ktActualSingularPeriodCochain s α (ktSingularCoeffGen ℝ ActualKTQuotient e) =
      ktClosedCoverRadialPrimitive α.1 (F (ktSingularVertex 1 1)) -
        ktClosedCoverRadialPrimitive α.1 (F (ktSingularVertex 1 0)) :=
  (ktActualSingularPeriodCochain_generator s α e).trans
    (ktActualSingularEdgePeriod_anySimplexLift s α e F hF)

theorem rawKTRealPeriodAnnihilatesLiteralTriangle
    (s : KTSingularRepresentatives) (α : KTClosedChartwiseOneForm)
    (T : C(stdSimplex ℝ (Fin 3),ActualKTQuotient)) :
    ktActualSingularPeriodCochain s α
      (ktSingularCoeffDTwo ℝ ActualKTQuotient (ktSingularCoeffGen ℝ ActualKTQuotient T)) = 0 :=
  DFunLike.congr_fun (ktActualSingularPeriodCochain_closed s α)
    (ktSingularCoeffGen ℝ ActualKTQuotient T)

theorem rawKTActualChartwisePrimitiveIsContinuousSingularCoboundary
    (s : KTSingularRepresentatives) (α : KTClosedChartwiseOneForm)
    (f : ActualKTQuotient → ℝ) (hf : KTAtlasIsPrimitive f α.1) :
    ktActualSingularPeriodCochain s α =
      ktRealSingularCoboundaryZero ActualKTQuotient (ktActualSingularVertexCochain ActualKTQuotient f) :=
  ktActualSingularPeriodCochain_of_primitive s α f hf

theorem rawKTActualComparisonUsesOriginalBasedLoopPeriod
    (s : KTSingularRepresentatives) (α : KTClosedChartwiseOneForm) {q : ActualKTQuotient} (p : Path q q) :
    ktActualSingularPeriodCochain s α (ktSingularCoeffGen ℝ ActualKTQuotient (ktSingularPathEdge p)) =
      (ktActualChartwiseHOnePeriodEquiv (ktActualChartwiseHOneMk α)).1
        (ktBasedLoopLabel (s.rep q) (s.projection q) p) :=
  (ktActualSingularPeriodCochain_generator s α (ktSingularPathEdge p)).trans
    (ktActualSingularEdgePeriod_loop s α p)

theorem rawKTActualClosedExactToContinuousSingularPeriodEquivalence
    (s : KTSingularRepresentatives) (α : KTClosedChartwiseOneForm) :
    ktActualChartwiseSingularPeriodEquiv s (ktActualChartwiseHOneMk α) =
      ktRealSingularCocycleClass ActualKTQuotient (ktActualSingularPeriodCocycle s α) :=
  ktActualChartwiseSingularPeriodEquiv_mk s α

#print axioms rawKTRealPeriodAnyContinuousEdgeLift
#print axioms rawKTRealPeriodAnnihilatesLiteralTriangle
#print axioms rawKTActualChartwisePrimitiveIsContinuousSingularCoboundary
#print axioms rawKTActualComparisonUsesOriginalBasedLoopPeriod
#print axioms rawKTActualClosedExactToContinuousSingularPeriodEquivalence
