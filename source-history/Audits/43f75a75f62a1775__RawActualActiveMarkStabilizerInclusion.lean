import CannasHarness.Chapter28ActualActiveMarkStabilizerInclusion
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Module
namespace RawActualActiveMarkStabilizerInclusion
open CannasHarness.Chapter28ActualStockIntegerBasisRealification
open CannasHarness.Chapter28ActualStockProperPeriodComplement
open CannasHarness.Chapter28StockProperPeriodSaturation

def rawTwoStockBasis : Basis (Fin 1⊕Fin 1) ℤ (Fin 2→ℤ) :=
  (Pi.basisFun ℤ (Fin 2)).reindex (@finSumFinEquiv 1 1).symm

theorem raw_active_block_has_real_rank_one :
    Module.finrank ℝ (stockLeftColumnSpan rawTwoStockBasis)=1 := by
  have h : LinearIndependent ℝ (fun i : Fin 1↦stockIntegralPeriodCast (rawTwoStockBasis (Sum.inl i))) := by
    simpa only [Function.comp_def,actualStockBasisRealification_apply] using
      (actualStockBasisRealification rawTwoStockBasis).linearIndependent.comp
        (Sum.inl : Fin 1→Fin 1⊕Fin 1) Sum.inl_injective
  exact (finrank_span_eq_card h).trans (Fintype.card_fin 1)

end RawActualActiveMarkStabilizerInclusion
#print axioms CannasHarness.Chapter28ActualActiveMarkStabilizerInclusion.actualActiveMarkedMaximum_span_le_stabilizer
#print axioms CannasHarness.Chapter28ActualActiveMarkStabilizerInclusion.actualActiveMarkedMaximum_leftMark_subset_stabilizer
#print axioms CannasHarness.Chapter28ActualActiveMarkStabilizerInclusion.actualActiveMarkedMaximum_leftMark_eq_stabilizer_of_line_rank
#print axioms RawActualActiveMarkStabilizerInclusion.raw_active_block_has_real_rank_one
