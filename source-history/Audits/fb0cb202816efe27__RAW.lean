import CannasHarness.Chapter17ActualKodairaThurstonIntegerCohomologyImage

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 135000

open CannasHarness.Ch17ActualKodairaThurston

theorem rawKTActualIntegerCochainCastOnSignedContinuousTriangle
    (b : KTActualIntegerCochain ActualKTQuotient 1)
    (S : C(stdSimplex ℝ (Fin 3),ActualKTQuotient)) :
    ktIntegerSingularCochainToReal ActualKTQuotient 1 b
      (ktSingularCoeffDTwo ℝ ActualKTQuotient (ktSingularCoeffGen ℝ ActualKTQuotient S)) =
        (b (FreeAbelianGroup.of (ktSingularFace S 0)) : ℝ) -
        (b (FreeAbelianGroup.of (ktSingularFace S 1)) : ℝ) +
        (b (FreeAbelianGroup.of (ktSingularFace S 2)) : ℝ) := by
  rw [ktSingularCoeffDTwo_generator,map_add,map_sub]
  simp only [ktIntegerSingularCochainToReal_on_generator]

theorem rawKTActualCoefficientImageIffAllIntegerCycles
    (s : KTSingularRepresentatives) (q : ActualKTQuotient)
    (b : KTActualRealSingularHOne ActualKTQuotient) :
    (∃ a : KTActualIntegerSingularCohomologyOne ActualKTQuotient,
      ktActualIntegerCohomologyToReal ActualKTQuotient a = b) ↔
        ∀ c : KTSingularCyclesOne ActualKTQuotient,
          ∃ k : ℤ, ktActualIntegralCycleEvaluation c b = (k : ℝ) := by
  change b ∈ (ktActualIntegerCohomologyToReal ActualKTQuotient).range ↔ _
  rw [ktActualIntegerCohomologyToReal_range s q]
  exact ktActualSingularIntegralPeriodLattice_iff_all_cycles s q b

theorem rawKTActualCoefficientImageDetectedOnLiteralPrintedLoops
    (s : KTSingularRepresentatives) (q : ActualKTQuotient)
    (b : KTActualRealSingularHOne ActualKTQuotient) :
    (∃ a : KTActualIntegerSingularCohomologyOne ActualKTQuotient,
      ktActualIntegerCohomologyToReal ActualKTQuotient a = b) ↔
      ∀ i : Fin 3, ∃ k : ℤ, ktActualIntegralCycleEvaluation
          (ktSingularLoopCycle (ktActualPeriodBasisLoop s q i)) b = (k : ℝ) := by
  change b ∈ (ktActualIntegerCohomologyToReal ActualKTQuotient).range ↔ _
  rw [ktActualIntegerCohomologyToReal_range s q]
  exact ktActualSingularIntegralPeriodLattice_iff_three_basis_cycles s q b

theorem rawKTActualIntegerWindingCochainLiteralBasisValue (s : KTSingularRepresentatives)
    (q : ActualKTQuotient) (n : ℤ×ℤ×ℤ) (i : Fin 3) :
    (ktActualIntegerWindingCocycle s n).1
      (FreeAbelianGroup.of (ktSingularPathEdge (ktActualPeriodBasisLoop s q i))) =
        ktSingularIntCoord n i :=
  ktActualIntegerWindingCocycle_basis s q n i

theorem rawKTActualIntegerClassMapHasNoKernel (s : KTSingularRepresentatives) (q : ActualKTQuotient)
    (a : KTActualIntegerSingularCohomologyOne ActualKTQuotient)
    (h : ktActualIntegerCohomologyToReal ActualKTQuotient a = 0) : a = 0 :=
  ktActualIntegerCohomologyToReal_injective s q
    (h.trans (map_zero (ktActualIntegerCohomologyToReal ActualKTQuotient)).symm)

#print axioms rawKTActualIntegerCochainCastOnSignedContinuousTriangle
#print axioms rawKTActualCoefficientImageIffAllIntegerCycles
#print axioms rawKTActualCoefficientImageDetectedOnLiteralPrintedLoops
#print axioms rawKTActualIntegerWindingCochainLiteralBasisValue
#print axioms rawKTActualIntegerClassMapHasNoKernel
