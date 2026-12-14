import CannasHarness.Chapter28ActualWholeHaarSliceMetric
import CannasHarness.Chapter28ActualPositiveMetricEigenbasis
import CannasHarness.Chapter28ActualRealDiagonalInverseRoot
import CannasHarness.Chapter28ActualSymplecticPositivePolarComplex

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
namespace CannasHarness.Chapter28ActualWholeHaarSlicePolar
open CannasHarness.Chapter28ActualWholeHaarSliceMetric
open CannasHarness.Chapter28ActualStockHaarSliceMetric
open CannasHarness.Chapter28ActualSymplecticMetricSkew
open CannasHarness.Chapter28ActualPositiveMetricEigenbasis
open CannasHarness.Chapter28ActualRealDiagonalInverseRoot
open CannasHarness.Chapter28ActualSymplecticPositivePolarComplex

variable {H E : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Exact whole-H invariant compatible J, obtained from averaging an
original basis dot form and taking the positive inverse root of the
actual metric-skew square. No invariant metric, complex coordinates,
or connectedness of H is imposed. -/
theorem exists_actualWholeHaarSliceCompatibleComplex
    (R : H →* (E ≃L[ℝ] E))
    (hR : Continuous (fun h : H ↦ (R h).toContinuousLinearMap))
    (B : BilinForm ℝ E) (hAlt : B.IsAlt) (hND : B.Nondegenerate)
    (hRB : ∀ (h : H) (x y : E), B (R h x) (R h y) = B x y) :
    ∃ J : E →ₗ[ℝ] E, (∀ x : E, J (J x) = -x) ∧
      (∀ x y : E, B (J x) (J y) = B x y) ∧
      (∀ x y : E, B x (J y) = B y (J x)) ∧
      (∀ x : E, x ≠ 0 → 0 < B x (J x)) ∧
      ∀ (h : H) (x : E), J (R h x) = R h (J x) := by
  let D := actualSliceBasisDot (Module.finBasis ℝ E)
  let g := actualWholeHaarSliceMetric R hR D
  obtain ⟨hSym,hPos,hG⟩ := actualWholeHaarSliceMetric_properties R hR D
    (actualSliceBasisDot_symmetric _) (actualSliceBasisDot_positive _)
  have hg : g.Nondegenerate := actualPositiveMetric_nondegenerate g hPos
  let A := actualMetricSkewOperator g B hg
  have hA := actualMetricSkewOperator_eval g B hg
  have hAi := actualMetricSkewOperator_injective g B hg hND
  have hAS := actualMetricSkewOperator_skew g B hg hSym hAlt
  have hAQ (h : H) (x : E) : A (R h x) = R h (A x) :=
    actualMetricSkewOperator_commutes g B hg (R h).toLinearEquiv (hG h) (hRB h) x
  obtain ⟨hLS,hLP⟩ := actualSkewPositiveSquare_properties g A hSym hPos hAi hAS
  let L := actualSkewPositiveSquare A
  obtain ⟨ι,b,-,r,hr,hb⟩ := exists_actualPositiveMetric_eigenbasis g L hSym hPos hLS hLP
  obtain ⟨K,hKS,hKP,hInv,hComm⟩ := exists_actualRealPositiveInverseRoot_of_basis g b r L hb hLS hPos hr
  have hKA : ∀ x : E, K (A x) = A (K x) :=
    hComm A (actualSkewPositiveSquare_commutes A A (fun _ ↦ rfl))
  have hKL : ∀ x : E, K (L x) = L (K x) := hComm L (fun _ ↦ rfl)
  let J := actualSymplecticPolarJ A K
  obtain ⟨hJ,-,hJB,hJBS,hJBP⟩ :=
    actualSymplecticPolarJ_properties g B A K hSym hA hAi hAS hKS hKP hInv hKA hKL
  have hJQ (h : H) (x : E) : J (R h x) = R h (J x) :=
    actualSymplecticPolarJ_commutes A K (R h).toLinearMap (hAQ h)
      (hComm _ (actualSkewPositiveSquare_commutes A (R h).toLinearMap (hAQ h))) x
  exact ⟨J,hJ,hJB,hJBS,hJBP,hJQ⟩

#print axioms exists_actualWholeHaarSliceCompatibleComplex
end CannasHarness.Chapter28ActualWholeHaarSlicePolar
