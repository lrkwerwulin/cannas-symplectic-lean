import CannasHarness.Chapter28ActualBookVertexMarkFromSameGerm

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
noncomputable section

open Set Function Module
namespace RawActualBookVertexMarkFromSameGerm
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28IntegerPrimitiveDualNormals
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter28ActualBookCovectorEdgeDuality
open CannasHarness.Chapter28ActualBookVertexDirectionCone
open CannasHarness.Chapter28ActualBookVertexTangentFacetMatching
open CannasHarness.Chapter28ActualBookVertexMarkFromSameGerm
open CannasHarness.Chapter28ActualOriginalBookMarkInputs

local notation "K" => Fin 2
local notation "R" => (K → ℝ)
local notation "V" => (R →L[ℝ] ℝ)
local notation "Z" => (K → ℤ)

private def center : V := ContinuousLinearMap.proj (0 : K) +
  (2 : ℝ) • (ContinuousLinearMap.proj (1 : K) : V)

private def translatedCorner (B : Basis K ℤ Z) : Set V :=
  finiteHalfspacePolytope (fun j ↦ realRow (actualIntegerOutwardBasis B j))
    (fun j ↦ center (realRow (actualIntegerOutwardBasis B j))) Finset.univ

private def translatedPresentation (B : Basis K ℤ Z) :
    ActualPrimitiveFacetPresentation K K (translatedCorner B) where
  indices := Finset.univ
  rows := actualIntegerOutwardBasis B
  bounds := fun i ↦ center (realRow (actualIntegerOutwardBasis B i))
  carrier := rfl
  witness := by
    intro i hi
    obtain ⟨y,hy,hOther⟩ := (actualBookEdgeDirectionPresentation B).witness i hi
    refine ⟨center+y,?_,?_⟩
    · change 0 < y (realRow (actualIntegerOutwardBasis B i)) at hy
      change center (realRow (actualIntegerOutwardBasis B i)) <
        center (realRow (actualIntegerOutwardBasis B i)) + y (realRow (actualIntegerOutwardBasis B i))
      linarith
    · intro j hj hji
      have hj' := hOther j hj hji
      change y (realRow (actualIntegerOutwardBasis B j)) ≤ 0 at hj'
      change center (realRow (actualIntegerOutwardBasis B j)) +
        y (realRow (actualIntegerOutwardBasis B j)) ≤ center (realRow (actualIntegerOutwardBasis B j))
      linarith
  unitReadout := fun j _ ↦ actualBookOutwardBasis_unitReadout B j

/-- Genuine marks are verified in an actual translated
corner of the literal book covector space. Neither a coordinate
germ nor a marking is an input to this test. -/
theorem raw_rank_two_translated_sameQ_coordinate_germ_mark (B : Basis K ℤ Z) :
    ActualBookActiveIntegralMarkAt (translatedPresentation B).rows (translatedPresentation B).bounds
      (translatedPresentation B).indices center := by
  classical
  let c := actualBookMomentCoordinates 2
  have hRead (z : R) (a : Z) : actualIntegerRealDot a z = (c.symm z) (actualIntegerVectorCast a) := by
    simpa only [c,ContinuousLinearEquiv.apply_symm_apply] using
      (actualBookMomentCoordinates_integer_read ((actualBookMomentCoordinates 2).symm z) a)
  have hImage (z : R) : z ∈ c '' translatedCorner B ↔ c.symm z ∈ translatedCorner B := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hx
    · intro hx
      exact ⟨c.symm z,hx,c.apply_symm_apply z⟩
  refine actualBookVertexMark_of_sameQ_coordinateIntegerGerm (translatedPresentation B) center
    (fun _ _ ↦ le_rfl) B univ isOpen_univ (mem_univ _) ?_
  intro z _
  change (z ∈ c '' translatedCorner B) ↔ _
  rw [hImage]
  constructor
  · intro hz i
    rw [hRead,actualBookMomentCoordinates_integer_read]
    exact hz i (Finset.mem_univ i)
  · intro hz i _
    have h := hz i
    rw [hRead,actualBookMomentCoordinates_integer_read] at h
    exact h

/-- The true inward integral edge step is feasible while the
negative step fails the literal active outward inequality. The
test rejects an unnoticed sign reversal. -/
theorem raw_rank_two_actual_inward_not_outward_step (B : Basis K ℤ Z) :
    center + actualBookIntegralEdgeCovector B 0 ∈ translatedCorner B ∧
    center - actualBookIntegralEdgeCovector B 0 ∉ translatedCorner B := by
  refine ⟨?_,?_⟩
  · intro j _
    change center (actualIntegerVectorCast (actualIntegerOutwardBasis B j)) +
      actualBookIntegralEdgeCovector B 0 (actualIntegerVectorCast (actualIntegerOutwardBasis B j)) ≤
        center (actualIntegerVectorCast (actualIntegerOutwardBasis B j))
    rw [actualBookIntegralEdge_outward_pairing]
    by_cases h : (0 : K) = j
    · rw [if_pos h]
      linarith
    · rw [if_neg h,neg_zero,add_zero]
  · intro h
    have hx := h 0 (Finset.mem_univ _)
    change center (actualIntegerVectorCast (actualIntegerOutwardBasis B 0)) -
      actualBookIntegralEdgeCovector B 0 (actualIntegerVectorCast (actualIntegerOutwardBasis B 0)) ≤
        center (actualIntegerVectorCast (actualIntegerOutwardBasis B 0)) at hx
    rw [actualBookIntegralEdge_outward_pairing,if_pos rfl] at hx
    linarith

#print axioms raw_rank_two_translated_sameQ_coordinate_germ_mark
#print axioms raw_rank_two_actual_inward_not_outward_step
end RawActualBookVertexMarkFromSameGerm
