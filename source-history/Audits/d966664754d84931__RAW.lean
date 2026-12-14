import CannasHarness.Chapter17ActualKodairaThurstonActualCoefficientHOne

set_option autoImplicit false
set_option warningAsError true

open CannasHarness.Ch17ActualKodairaThurston

theorem rawKTActualIntegralChangeOfSingularBoundaryToReal
    (c : FreeAbelianGroup (C(stdSimplex ℝ (Fin 3),ActualKTQuotient))) :
    ktSingularCoeffDTwo ℝ ActualKTQuotient (ktSingularChainToCoeff ℝ ActualKTQuotient 2 c) =
      ktSingularChainToCoeff ℝ ActualKTQuotient 1 (ktSingularBoundaryTwo ActualKTQuotient c) :=
  ktSingularCoeffDTwo_commutes_with_integral ℝ ActualKTQuotient c

theorem rawKTActualRealHOneBasisFromIntegralCycles
    (s : KTSingularRepresentatives) (q : ActualKTQuotient) (i : Fin 3) :
    (ktActualCoeffHOneEquiv ℝ s q).symm (Pi.single i (1:ℝ)) =
      ktSingularHOneToCoeff ℝ ActualKTQuotient (ktSingularFromIntegralWinding s q (ktSingularIntBasis i)) :=
  ktSingularFromCoeffWinding_basis ℝ s q i

theorem rawKTActualRationalSingularHOneDimThree :
    Module.finrank ℚ (KTLiteralCoeffHOne ℚ ActualKTQuotient) = 3 :=
  ktActualCoeffHOne_dimension_three ℚ

theorem rawKTActualRealSingularBettiOneOdd :
    Module.finrank ℝ (KTLiteralCoeffHOne ℝ ActualKTQuotient) = 3 ∧
      Odd (Module.finrank ℝ (KTLiteralCoeffHOne ℝ ActualKTQuotient)) :=
  ⟨ktActualCoeffHOne_dimension_three ℝ,ktActualRealSingularBettiOne_odd⟩

#print axioms rawKTActualIntegralChangeOfSingularBoundaryToReal
#print axioms rawKTActualRealHOneBasisFromIntegralCycles
#print axioms rawKTActualRationalSingularHOneDimThree
#print axioms rawKTActualRealSingularBettiOneOdd
