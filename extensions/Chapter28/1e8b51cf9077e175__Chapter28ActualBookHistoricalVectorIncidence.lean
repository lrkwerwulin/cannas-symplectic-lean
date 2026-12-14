import CannasHarness.Chapter28ActualBookCoordinateFaceTransport
import CannasHarness.Chapter28ActualBookFiniteHIncidentEdgeMark

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
namespace CannasHarness.Chapter28ActualBookHistoricalVectorIncidence
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28ActualBookCovectorEdgeDuality
open CannasHarness.Chapter28ActualBookFiniteActiveWholeEdge
open CannasHarness.Chapter28ActualBookFiniteHIncidentEdgeMark
open CannasHarness.Chapter28ActualBookCoordinateFaceTransport

variable {n : ℕ}
local notation "K" => Fin n
local notation "R" => RealEdgeVector n
local notation "W" => (R →L[ℝ] ℝ)
local notation "Z" => IntegerEdgeVector n
local notation "C" => actualBookMomentCoordinates n

/-- Literal body of the archived Chapter 28 real-vector incidence
predicate used by Chapter 29. Positivity of length belongs to a
separate binder there. This checked interface does not import the
archived realization or its old compiled dependency graph. -/
def ActualBookHistoricalVectorEdgeBody
    (Y : Set R) (p : R) (B : Basis K ℤ Z) (len : K → ℝ) : Prop :=
  ∀ F : Set R,
    (IsExtreme ℝ (convexHull ℝ Y) F ∧
      (∃ a b : R, a ≠ b ∧ F = segment ℝ a b) ∧ p ∈ F) ↔
    ∃ i : K, F = segment ℝ p (p + len i • actualIntegerVectorCast (B i))

/-- Exact alignment of the two complete incidence inputs at the
same actual vertex. Whole nondegenerate extreme faces count in
both directions, and the same integer basis and lengths survive
the coordinate conversion, without any extra linear frame. -/
theorem actualBookCoordinates_completeIncidence_iff_historicalVectorBody
    (X : Set W) (p : W) (B : Basis K ℤ Z) (len : K → ℝ) :
    ActualBookFiniteHCompleteIntegerIncidence (convexHull ℝ X) p B len ↔
      (∀ i, 0 < len i) ∧ ActualBookHistoricalVectorEdgeBody (C '' X) (C p) B len := by
  have hFaces (F : Set W) : ActualBookWholeIncidentEdge (convexHull ℝ X) p F ↔
      IsExtreme ℝ (convexHull ℝ (C '' X)) (C '' F) ∧
        (∃ a b : R, a ≠ b ∧ C '' F = segment ℝ a b) ∧ C p ∈ C '' F := by
    rw [← actualBookCoordinates_image_finiteCarrier X]
    exact actualBookCoordinates_wholeEdge_iff (convexHull ℝ X) F p
  have hLabel (F : Set W) :
      (∃ i : K, F = segment ℝ p (p + len i • actualBookIntegralEdgeCovector B i)) ↔
        (∃ i : K, C '' F = segment ℝ (C p) (C p + len i • actualIntegerVectorCast (B i))) := by
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i,actualBookCoordinates_labelledSegment_image B p (len i) i⟩
    · rintro ⟨i,hi⟩
      refine ⟨i,Set.image_injective.mpr (C).injective ?_⟩
      exact hi.trans (actualBookCoordinates_labelledSegment_image B p (len i) i).symm
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro U
    have hU : C '' (C ⁻¹' U) = U := image_preimage_eq _ (C).surjective
    rw [← hU]
    exact (hFaces (C ⁻¹' U)).symm.trans ((h.2 (C ⁻¹' U)).trans (hLabel (C ⁻¹' U)))
  · rintro ⟨hLen,hVec⟩
    refine ⟨hLen,?_⟩
    intro F
    exact (hFaces F).trans ((hVec (C '' F)).trans (hLabel F).symm)

/-- The actual finite set of book covectors yields the exact input
shape needed by the older vector realization: finite original
generators, nonempty hull, a chosen integral basis and positive
lengths at every actual vector extreme vertex, and the full
literal vector incidence body. No geometric conclusion of
realization is used or asserted. -/
theorem exists_actualBookCoordinates_historicalVectorInput
    (X : Set W) (hFin : X.Finite) (hNe : X.Nonempty)
    (hEdges : ∀ p ∈ (convexHull ℝ X).extremePoints ℝ,
      ∃ (B : Basis K ℤ Z) (len : K → ℝ), ActualBookFiniteHCompleteIntegerIncidence (convexHull ℝ X) p B len) :
    let Y := C '' X
    Y.Finite ∧ (convexHull ℝ Y).Nonempty ∧
      ∃ (B : ↥((convexHull ℝ Y).extremePoints ℝ) → Basis K ℤ Z)
        (len : ↥((convexHull ℝ Y).extremePoints ℝ) → K → ℝ),
        (∀ p i, 0 < len p i) ∧ ∀ p, ActualBookHistoricalVectorEdgeBody Y p.val (B p) (len p) := by
  let Y := C '' X
  have hFinY : Y.Finite := hFin.image _
  obtain ⟨x,hx⟩ := hNe
  have hNeY : (convexHull ℝ Y).Nonempty := ⟨C x,subset_convexHull ℝ Y (mem_image_of_mem C hx)⟩
  have hOne (q : ↥((convexHull ℝ Y).extremePoints ℝ)) :
      ∃ (B : Basis K ℤ Z) (len : K → ℝ), (∀ i, 0 < len i) ∧
        ActualBookHistoricalVectorEdgeBody Y q.val B len := by
    let p := (C).symm q.val
    have hp : p ∈ (convexHull ℝ X).extremePoints ℝ :=
      (actualBookCoordinates_extremeVertex_iff X p).mp
        (by simpa only [p,(C).apply_symm_apply] using q.property)
    obtain ⟨B,len,hInc⟩ := hEdges p hp
    have he := (actualBookCoordinates_completeIncidence_iff_historicalVectorBody X p B len).mp hInc
    refine ⟨B,len,he.1,?_⟩
    simpa only [p,(C).apply_symm_apply] using he.2
  classical
  choose B len hLen hData using hOne
  exact ⟨hFinY,hNeY,B,len,hLen,hData⟩

#print axioms actualBookCoordinates_completeIncidence_iff_historicalVectorBody
#print axioms exists_actualBookCoordinates_historicalVectorInput
end CannasHarness.Chapter28ActualBookHistoricalVectorIncidence
