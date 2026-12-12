import CannasHarness.Chapter28ActualBookNativeComparisonFromSignedColumns

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Module
open scoped Manifold ContDiff BigOperators
namespace RawActualBookNativeComparisonFromSignedColumns
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockIntegerPeriodIntertwiner
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookSignedMomentQuadratics
open CannasHarness.Chapter28ActualBookNativeComparisonFromSignedColumns

def mixedMatrix (_:Unit) (j:Fin 2) : ℤ := if j=0 then -2 else 5
def distinctRates (j:Fin 2) : ℝ := if j=0 then 3 else 4

theorem raw_signed_two_rates_actual_stock_line (r:ℝ) :
    integerTorusHom mixedMatrix (actualTorusPeriodization (r•distinctRates)) ()=
      Circle.exp (2*Real.pi*(r*14)) := by
  have h := congrArg (fun f:Unit→Circle↦f ()) (actualIntegerTorusHom_periodLine mixedMatrix distinctRates r)
  rw [h]
  change Circle.exp (2*Real.pi*(r*actualRealPeriodMatrix mixedMatrix distinctRates ()))=_
  have he : actualRealPeriodMatrix mixedMatrix distinctRates ()=14 := by
    norm_num [actualRealPeriodMatrix,mixedMatrix,distinctRates,Fin.sum_univ_two]
  rw [he]

def activeFreeIndices : Unit⊕Unit ≃ Fin 2 where
  toFun i := match i with
    | Sum.inl _ => 0
    | Sum.inr _ => 1
  invFun i := if i=0 then Sum.inl () else Sum.inr ()
  left_inv := by
    intro x
    cases x with
    | inl z => cases z; decide
    | inr z => cases z; decide
  right_inv := by intro i; fin_cases i <;> decide

def actualTwoColumns : Basis (Unit⊕Unit) ℝ (Fin 2→ℝ) :=
  (Pi.basisFun ℝ (Fin 2)).reindex activeFreeIndices.symm

theorem raw_active_and_free_covector_sign :
    let R := actualTwoColumns
    let L := actualBookMarkedNativeMomentRead R 0 (fun _↦3) (fun _↦-7)
    L (actualBookMarkedNativeBasis R (Sum.inl ()))= -7 ∧
      L (actualBookMarkedNativeBasis R (Sum.inr ()))=3 := by
  dsimp
  constructor <;> rw [actualBookMarkedNativeMomentRead_apply_basis] <;> simp

def actualComplexPair (j:Fin 2) : ℂ :=
  if j=0 then 3+4*Complex.I else 5+12*Complex.I

theorem raw_two_nonzero_actual_signed_squares :
    actualBookSignedAllWeightBilinear (ContinuousLinearEquiv.refl ℝ (Fin 2→ℂ))
      (fun i:Fin 2↦i) 2 actualComplexPair actualComplexPair= -388 := by
  rw [actualBookSignedAllWeightBilinear_diag]
  norm_num [Fin.sum_univ_two,actualComplexPair,Complex.normSq_apply, Complex.mul_re, Complex.mul_im]

#print axioms actualIntegerTorusHom_periodLine
#print axioms actualIntegerTorusHom_periodJet
#print axioms actualRealPeriodMatrix_basis
#print axioms actualBookMarkedNativeBasis_apply
#print axioms actualBookMarkedNativeMomentRead_apply_basis
#print axioms actualBookMarkedNativeMomentRead_unique
#print axioms actualBookStockFreePairing_basis
#print axioms actualBookStockFreeMonomial_smooth
#print axioms actualBookStockFreeMonomial_derivative_basis
#print axioms actualBookMarkedNativeMomentRead_free
#print axioms actualBookSignedWeightBilinear_diag
#print axioms actualBookSignedAllWeightBilinear_diag
#print axioms actualBookMarkedDiagonalPeriod_native_basis
#print axioms actualBookMarkedNativeMomentRead_slice
#print axioms exists_actualBookNativeComparison_from_signedColumns
#print axioms raw_signed_two_rates_actual_stock_line
#print axioms raw_active_and_free_covector_sign
#print axioms raw_two_nonzero_actual_signed_squares
end RawActualBookNativeComparisonFromSignedColumns
