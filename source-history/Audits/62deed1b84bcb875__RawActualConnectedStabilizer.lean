import CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit
import CannasHarness.Chapter28ActualMarkedMomentConeDetectsStabilizer
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
noncomputable section
open Set Filter Function Topology LinearMap Module
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28StockProperPeriodSaturation
open CannasHarness.Chapter28StockConnectedStabilizerExponential
open CannasHarness.Chapter28ActualStabilizerRationalPeriodBasis
open CannasHarness.Chapter28ActualMarkedIntegerBasisTorusEquivalence
open CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit
open CannasHarness.Chapter28ActualMarkedMomentConeDetectsStabilizer

namespace RawActualConnectedStabilizer

def diagonalCircle : Circle→* (Fin 2→Circle) where
  toFun z _ := z
  map_one' := rfl
  map_mul' _ _ := rfl

theorem diagonalCircle_continuous : Continuous diagonalCircle := continuous_pi (fun _ => continuous_id)

theorem actualDiagonal_closed : IsClosed (diagonalCircle.range : Set (Fin 2→Circle)) :=
  (isCompact_range diagonalCircle_continuous).isClosed

theorem actualDiagonal_connected : IsConnected (diagonalCircle.range : Set (Fin 2→Circle)) := by
  change IsConnected (range diagonalCircle)
  simpa only [image_univ] using isConnected_univ.image diagonalCircle diagonalCircle_continuous.continuousOn

theorem actualDiagonal_line : ∀ t : ℝ,
    (fun _ : Fin 2 => t) ∈ fullRealLineSpace (actualTorusClosedLift diagonalCircle.range) := by
  intro t s
  exact ⟨periodOneCircle (s*t),rfl⟩

example : diagonalCircle.range=stockLineSpaceExponential diagonalCircle.range :=
  stockConnectedStabilizer_eq_line_exponential _ actualDiagonal_closed actualDiagonal_connected

example {I : Type}
    (b : Basis I ℤ (stockProperPeriodSubmodule (fullRealLineSpace (actualTorusClosedLift diagonalCircle.range)))) :
    fullRealLineSpace (actualTorusClosedLift diagonalCircle.range) =
      Submodule.span ℝ (range (fun i : I => stockIntegralPeriodCast (b i : Fin 2→ℤ))) :=
  actualClosedStabilizer_prescribed_period_basis_spans _ actualDiagonal_closed b

example (u : Fin 2→Circle) :
    (actualStockBasisTorusIso (Pi.basisFun ℤ (Fin 2))).symm
        (actualStockBasisTorusIso (Pi.basisFun ℤ (Fin 2)) u)=u :=
  MulEquiv.symm_apply_apply _ _

example (F : ((Fin 1⊕Fin 1)→Circle)≃*(Fin 2→Circle)) (z : Fin 2→Circle) :
    ∃! p : (Fin 1→Circle)×(Fin 1→Circle), F (stockLeftCirclePart p.1)*F (stockRightCirclePart p.2)=z :=
  actualTwoBlockTorusFactors_unique F z

example {I J : Type} (u : I→Fin 2→ℝ) (v : J→Fin 2→ℝ)
    (h : (fun ξ => ξ∈actualMarkedMomentCone u) =ᶠ[𝓝 0] (fun ξ => ξ∈actualMarkedMomentCone v)) :
    Submodule.span ℝ (range u)=Submodule.span ℝ (range v) :=
  actualMarkedMomentCone_eq_implies_same_normal_span _ _ (actualMarkedMomentCone_eq_of_germ _ _ h)

theorem outward_cone_sign_rejects_positive :
    (ContinuousLinearMap.id ℝ ℝ) ∉ actualMarkedMomentCone (fun _ : Fin 1 => (1:ℝ)) := by
  intro h
  have hz : (1:ℝ)≤0 := h 0
  norm_num at hz

end RawActualConnectedStabilizer

#print axioms CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit.stockLeftCirclePart
#print axioms CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit.stockRightCirclePart
#print axioms CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit.stockLeftRealPart
#print axioms CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit.stockPeriodization_leftPart
#print axioms CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit.stockLeft_mul_right_parts
#print axioms CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit.actualTwoBlockTorusFactors_unique
#print axioms CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit.stockRealCoordinates_eq_cols_sum
#print axioms CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit.stockRealCoordinates_left_eq_cols_sum
#print axioms CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit.stockRealCoordinates_left_range
#print axioms CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit.stockBasisTorusIso_left_range
#print axioms CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit.actualConnectedStabilizer_prescribed_marked_split
#print axioms CannasHarness.Chapter28ActualMarkedIntegerBasisTorusEquivalence.markedPeriodization_surjective
#print axioms CannasHarness.Chapter28ActualMarkedIntegerBasisTorusEquivalence.integerMatrixTorusHom_periodization
#print axioms CannasHarness.Chapter28ActualMarkedIntegerBasisTorusEquivalence.actualStockBasisTorus_leftInverse
#print axioms CannasHarness.Chapter28ActualMarkedIntegerBasisTorusEquivalence.actualStockBasisTorus_rightInverse
#print axioms CannasHarness.Chapter28ActualMarkedIntegerBasisTorusEquivalence.actualStockBasisTorusIso
#print axioms CannasHarness.Chapter28ActualMarkedIntegerBasisTorusEquivalence.actualStockBasisTorusIso_smooth
#print axioms CannasHarness.Chapter28ActualMarkedIntegerBasisTorusEquivalence.actualStockBasisTorusIso_symm_smooth
#print axioms CannasHarness.Chapter28ActualMarkedIntegerBasisTorusEquivalence.actualStockBasisTorusHomeomorph
#print axioms CannasHarness.Chapter28ActualMarkedIntegerBasisTorusEquivalence.actualStockBasisTorusIso_derivative
#print axioms CannasHarness.Chapter28ActualMarkedIntegerBasisTorusEquivalence.actualStockBasisTorusIso_symm_derivative
#print axioms CannasHarness.Chapter28ActualMarkedIntegerBasisTorusEquivalence.actualStockBasisTorusIso_periodization
#print axioms CannasHarness.Chapter28ActualMarkedMomentConeDetectsStabilizer.actualMarkedMomentCone
#print axioms CannasHarness.Chapter28ActualMarkedMomentConeDetectsStabilizer.actualMarkedMomentCone_smul_mem_iff
#print axioms CannasHarness.Chapter28ActualMarkedMomentConeDetectsStabilizer.actualMarkedMomentCone_eq_of_germ
#print axioms CannasHarness.Chapter28ActualMarkedMomentConeDetectsStabilizer.actualMarkedMomentCone_lineality
#print axioms CannasHarness.Chapter28ActualMarkedMomentConeDetectsStabilizer.actualMarkedMomentCone_eq_implies_same_normal_span
#print axioms CannasHarness.Chapter28ActualMarkedMomentConeDetectsStabilizer.actualMarkedMomentGerm_determines_connected_stabilizer
#print axioms CannasHarness.Chapter28ActualStabilizerRationalPeriodBasis.actualClosedStabilizer_prescribed_period_basis_spans
#print axioms CannasHarness.Chapter28ActualStabilizerRationalPeriodBasis.actualClosedStabilizer_prescribed_period_basis_complement
#print axioms CannasHarness.Chapter28StockConnectedStabilizerExponential.stockLineSpaceExponential
#print axioms CannasHarness.Chapter28StockConnectedStabilizerExponential.stockLineSpaceExponential_le
#print axioms CannasHarness.Chapter28StockConnectedStabilizerExponential.stockClosedLift_exists_open_zero_line_neighborhood
#print axioms CannasHarness.Chapter28StockConnectedStabilizerExponential.stockLineSpaceExponential_open_in
#print axioms CannasHarness.Chapter28StockConnectedStabilizerExponential.stockConnectedStabilizer_eq_line_exponential
#print axioms RawActualConnectedStabilizer.actualDiagonal_closed
#print axioms RawActualConnectedStabilizer.actualDiagonal_connected
#print axioms RawActualConnectedStabilizer.actualDiagonal_line
#print axioms RawActualConnectedStabilizer.outward_cone_sign_rejects_positive
