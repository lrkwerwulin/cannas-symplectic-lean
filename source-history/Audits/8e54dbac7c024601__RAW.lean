import CannasHarness.Chapter17ActualKodairaThurstonSingularIntegralPeriodLattice

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 130000

open scoped BigOperators
open CannasHarness.Ch17ActualKodairaThurston

theorem rawKTAllLiteralIntegerCyclePeriodsIffUniqueZSpan
    (s : KTSingularRepresentatives) (q : ActualKTQuotient)
    (b : KTActualRealSingularHOne ActualKTQuotient) :
    (∀ c : KTSingularCyclesOne ActualKTQuotient,
      ∃ k : ℤ, ktActualIntegralCycleEvaluation c b = (k : ℝ)) ↔
    ∃! n : ℤ × ℤ × ℤ, b =
      ∑ i : Fin 3, ktSingularIntCoord n i • ktActualSingularIntegralPeriodBasicClass s i :=
  (ktActualSingularIntegralPeriodLattice_iff_all_cycles s q b).symm.trans
    (ktActualSingularIntegralPeriodLattice_unique_combination s b)

theorem rawKTThreeLiteralPrintedLoopTestsSuffice
    (s : KTSingularRepresentatives) (q : ActualKTQuotient)
    (b : KTActualRealSingularHOne ActualKTQuotient) :
    (∀ i : Fin 3, ∃ k : ℤ, ktActualIntegralCycleEvaluation
        (ktSingularLoopCycle (ktActualPeriodBasisLoop s q i)) b = (k : ℝ)) ↔
    (∀ c : KTSingularCyclesOne ActualKTQuotient,
      ∃ k : ℤ, ktActualIntegralCycleEvaluation c b = (k : ℝ)) :=
  (ktActualSingularIntegralPeriodLattice_iff_three_basis_cycles s q b).symm.trans
    (ktActualSingularIntegralPeriodLattice_iff_all_cycles s q b)

theorem rawKTRealCocycleEvaluationOnAnActualIntegerCycle
    (c : KTSingularCyclesOne ActualKTQuotient) (b : KTActualRealCocycles ActualKTQuotient) :
    ktActualIntegralCycleEvaluation c (ktRealSingularCocycleClass ActualKTQuotient b) =
      b.1 (ktSingularChainToCoeff ℝ ActualKTQuotient 1 c.1) :=
  ktActualIntegralCycleEvaluation_class c b

theorem rawKTConcreteBasicFormsAndLiteralIntegerLoopBasisAreDual
    (s : KTSingularRepresentatives) (q : ActualKTQuotient) (i j : Fin 3) :
    ktActualIntegralCycleEvaluation (ktSingularLoopCycle (ktActualPeriodBasisLoop s q j))
      (ktActualChartwiseSingularPeriodEquiv s (ktActualChartwiseHOneMk
        (ktClosedCoordinateOneForm (ktIntegralTripleCast (ktSingularIntBasis i))))) =
      if i = j then 1 else 0 :=
  ktActualSingularIntegralPeriodBasicClass_dual s q i j

theorem rawKTChartwiseLatticeIsGenuineIntegralTripleSubgroup :
    Nonempty ((ℤ × ℤ × ℤ) ≃+ ↥ktActualIntegralPeriodLattice) := ⟨ktActualIntegralPeriodLatticeEquiv⟩

#print axioms rawKTAllLiteralIntegerCyclePeriodsIffUniqueZSpan
#print axioms rawKTThreeLiteralPrintedLoopTestsSuffice
#print axioms rawKTRealCocycleEvaluationOnAnActualIntegerCycle
#print axioms rawKTConcreteBasicFormsAndLiteralIntegerLoopBasisAreDual
#print axioms rawKTChartwiseLatticeIsGenuineIntegralTripleSubgroup
