import CannasHarness.Chapter28ActualFullSliceSignedGenerator

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
namespace RawActualFullSliceSignedGenerator
open CannasHarness.Chapter28ActualFullSliceSignedGenerator
open CannasHarness.Chapter28ActualMatchedComplexSliceReindex

theorem raw_negative_rate_primitive :
    HasDerivAt (fun t:ℝ↦(Circle.exp (2*Real.pi*(-2)*t):ℂ))
      (((2*Real.pi*(-2):ℝ):ℂ)*Complex.I) 0 :=
  actualSignedStockCircle_complex_derivative (-2)

theorem raw_single_slice_pair_nonpositive (w:Fin 1→ℂ) :
    actualStandardSlicePair (fun k↦(((2*Real.pi*1:ℝ):ℂ)*Complex.I)*w k) w≤0 := by
  let g : ℝ→(Fin 1→ℂ) := fun t k↦(Circle.exp (2*Real.pi*1*t):ℂ)*w k
  have hg : HasDerivAt g (fun k↦(((2*Real.pi*1:ℝ):ℂ)*Complex.I)*w k) 0 := by
    apply hasFDerivAtFilter_pi'.mpr
    intro k
    exact (actualSignedStockCircle_complex_derivative 1).mul_const (w k)
  exact actualSlicePhaseDerivative_nonpositive_of_nonneg_rates
    (ContinuousLinearEquiv.refl ℝ (Fin 1→ℂ)) (fun _↦1) g w _ hg (fun _ _↦rfl)
    (fun _↦zero_le_one)

end RawActualFullSliceSignedGenerator
#print axioms CannasHarness.Chapter28ActualFullSliceSignedGenerator.actualSignedStockCircle_complex_derivative
#print axioms CannasHarness.Chapter28ActualFullSliceSignedGenerator.actualSlicePhaseDerivative_signedPair
#print axioms CannasHarness.Chapter28ActualFullSliceSignedGenerator.actualSlicePhaseDerivative_nonpositive_of_nonneg_rates
#print axioms RawActualFullSliceSignedGenerator.raw_negative_rate_primitive
#print axioms RawActualFullSliceSignedGenerator.raw_single_slice_pair_nonpositive
