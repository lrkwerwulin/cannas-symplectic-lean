import CannasHarness.Chapter17ActualKodairaThurstonGridNoPositiveExterior

set_option autoImplicit false
set_option warningAsError true

open Set
open scoped BigOperators ContDiff
open CannasHarness.Ch17ActualKodairaThurston

/-- Concrete four-mesh test with simultaneous real and imaginary carries. -/
theorem rawKTGridN4PermutationWrap :
    ktGridTwistedPermutation 1
      ((1 : Fin (ktGridEvenSize 1)),(3 : Fin (ktGridEvenSize 1)),(0 : Fin (ktGridEvenSize 1))) =
      ((1 : Fin (ktGridEvenSize 1)),(0 : Fin (ktGridEvenSize 1)),(2 : Fin (ktGridEvenSize 1))) := by
  rfl

theorem rawKTOriginalComplexDeckAllGridBoundarySums
    (β : KTComplex → (KTComplex [⋀^Fin 3]→L[ℝ] ℝ))
    (h : ∀ (g : Coordinates) (w : KTComplex),
      (β (ktComplexDeck g w)).compContinuousLinearMap
        ((ktComplexDeckLinear g).restrictScalars ℝ) = β w)
    (k : ℕ) (q : Fin 4) :
    (∑ i : KTGridIndex3 (ktGridEvenSize k), β (ktGridFacePoint q 1 i) (Fin.removeNth q ktGridBasis)) =
      ∑ i : KTGridIndex3 (ktGridEvenSize k), β (ktGridFacePoint q 0 i) (Fin.removeNth q ktGridBasis) :=
  ktGrid_actual_face_sums_cancel β h k q

theorem rawKTOriginalActualMeshTotalSignedZero
    (β : KTComplex → (KTComplex [⋀^Fin 3]→L[ℝ] ℝ))
    (h : ∀ (g : Coordinates) (w : KTComplex),
      (β (ktComplexDeck g w)).compContinuousLinearMap
        ((ktComplexDeckLinear g).restrictScalars ℝ) = β w)
    (k : ℕ) :
    (∑ x : Fin 4 → Fin (ktGridEvenSize k),
      ∑ q : Fin 4, (-1 : ℝ)^q.val * ktGridDirectionalDifference β (ktGridEvenSize k) q x) = 0 :=
  ktGrid_actual_oriented_sum_zero β h k

theorem rawKTOriginalComplexCoverNoStrictlyPositiveOrdinaryExterior
    (β : KTComplex → (KTComplex [⋀^Fin 3]→L[ℝ] ℝ))
    (hc : ContDiff ℝ 1 β)
    (h : ∀ (g : Coordinates) (w : KTComplex),
      (β (ktComplexDeck g w)).compContinuousLinearMap
        ((ktComplexDeckLinear g).restrictScalars ℝ) = β w) :
    ¬ ∀ x ∈ (Set.Icc (0 : Fin 4 → ℝ) 1), 0 <
      (ContinuousAlternatingMap.alternatizeUncurryFin
        (fderiv ℝ β (ktGridComplexPoint (x 0) (x 1) (x 2) (x 3)))) ktGridBasis := by
  intro hx
  apply ktGrid_actual_no_strictly_positive_exterior_on_box β hc h
  rintro _ ⟨x,hx0,rfl⟩
  exact hx x hx0

#print axioms rawKTGridN4PermutationWrap
#print axioms rawKTOriginalComplexDeckAllGridBoundarySums
#print axioms rawKTOriginalActualMeshTotalSignedZero
#print axioms rawKTOriginalComplexCoverNoStrictlyPositiveOrdinaryExterior
