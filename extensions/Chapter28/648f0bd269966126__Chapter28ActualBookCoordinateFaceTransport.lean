import CannasHarness.Chapter28ActualBookCovectorEdgeDuality
import CannasHarness.Chapter28ActualBookFiniteActiveWholeEdge
import Mathlib.Analysis.Convex.Extreme

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
namespace CannasHarness.Chapter28ActualBookCoordinateFaceTransport
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28ActualBookCovectorEdgeDuality
open CannasHarness.Chapter28ActualBookFiniteActiveWholeEdge

variable {A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]

/-- Whole extreme subsets, not just single points, are transported
in both directions by the same real linear equivalence. -/
theorem actualLinearCoordinates_image_isExtreme_iff
    (L : A ≃ₗ[ℝ] B) (P F : Set A) :
    IsExtreme ℝ (L '' P) (L '' F) ↔ IsExtreme ℝ P F := by
  have hSeg (x y : A) : L '' openSegment ℝ x y = openSegment ℝ (L x) (L y) :=
    image_openSegment ℝ L.toLinearMap.toAffineMap x y
  constructor
  · intro h
    refine ⟨fun u hu ↦ L.injective.mem_set_image.mp (h.subset (mem_image_of_mem L hu)),?_⟩
    intro x hx y hy z hz hZ
    have hzL : L z ∈ openSegment ℝ (L x) (L y) := hSeg x y ▸ mem_image_of_mem L hZ
    exact L.injective.mem_set_image.mp (h.left_mem_of_mem_openSegment
      (mem_image_of_mem L hx) (mem_image_of_mem L hy) (mem_image_of_mem L hz) hzL)
  · intro h
    refine ⟨image_mono h.subset,?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ hZ
    have hzL : L z ∈ L '' openSegment ℝ x y := (hSeg x y).symm ▸ hZ
    exact mem_image_of_mem L (h.left_mem_of_mem_openSegment hx hy hz
      (L.injective.mem_set_image.mp hzL))

variable {n : ℕ}
local notation "R" => RealEdgeVector n
local notation "W" => (R →L[ℝ] ℝ)
local notation "C" => actualBookMomentCoordinates n

/-- The literal covector hull becomes exactly the vector hull.
There is no scale, translation or replacement of generators. -/
theorem actualBookCoordinates_image_finiteCarrier (X : Set W) :
    C '' convexHull ℝ X = convexHull ℝ (C '' X) :=
  (C).toLinearMap.image_convexHull X

theorem actualBookCoordinates_extremeVertex_iff (X : Set W) (p : W) :
    C p ∈ (convexHull ℝ (C '' X)).extremePoints ℝ ↔ p ∈ (convexHull ℝ X).extremePoints ℝ := by
  rw [← actualBookCoordinates_image_finiteCarrier X, ← image_extremePoints C (convexHull ℝ X)]
  exact (C).injective.mem_set_image

/-- The geometric covector notion of a whole incident edge is
equivalent to the literal vector notion on the image under the
actual book coordinates, with distinct endpoints and incidence
preserved in both directions. -/
theorem actualBookCoordinates_wholeEdge_iff (P F : Set W) (p : W) :
    ActualBookWholeIncidentEdge P p F ↔
    IsExtreme ℝ (C '' P) (C '' F) ∧
      (∃ a b : R, a ≠ b ∧ C '' F = segment ℝ a b) ∧ C p ∈ C '' F := by
  have hEs : IsExtreme ℝ (C '' P) (C '' F) ↔ IsExtreme ℝ P F :=
    actualLinearCoordinates_image_isExtreme_iff (C).toLinearEquiv P F
  rw [ActualBookWholeIncidentEdge, hEs, (C).injective.mem_set_image]
  constructor
  · rintro ⟨hF,⟨a,b,hab,hSame⟩,hp⟩
    refine ⟨hF,⟨C a,C b,fun h ↦ hab ((C).injective h),?_⟩,hp⟩
    rw [hSame]
    exact image_segment ℝ (C).toLinearMap.toAffineMap a b
  · rintro ⟨hF,⟨x,y,hxy,hXY⟩,hp⟩
    obtain ⟨a,rfl⟩ := (C).surjective x
    obtain ⟨b,rfl⟩ := (C).surjective y
    refine ⟨hF,⟨a,b,fun hab ↦ hxy (congrArg C hab),?_⟩,hp⟩
    apply Set.image_injective.mpr (C).injective
    rw [hXY]
    exact (image_segment ℝ (C).toLinearMap.toAffineMap a b).symm

/-- The actual normalized edge is sent to the historical literal
unscaled integer column with the very same positive (or arbitrary
real) length parameter. -/
theorem actualBookCoordinates_labelledSegment_image
    (B : Basis (Fin n) ℤ (IntegerEdgeVector n)) (p : W) (l : ℝ) (i : Fin n) :
    C '' segment ℝ p (p + l • actualBookIntegralEdgeCovector B i) =
      segment ℝ (C p) (C p + l • actualIntegerVectorCast (B i)) := by
  rw [show C '' segment ℝ p (p + l • actualBookIntegralEdgeCovector B i) =
      segment ℝ (C p) (C (p + l • actualBookIntegralEdgeCovector B i)) from
    image_segment ℝ (C).toLinearMap.toAffineMap p _]
  rw [map_add,map_smul,actualBookIntegralEdgeCovector,(C).apply_symm_apply]

#print axioms actualLinearCoordinates_image_isExtreme_iff
#print axioms actualBookCoordinates_image_finiteCarrier
#print axioms actualBookCoordinates_extremeVertex_iff
#print axioms actualBookCoordinates_wholeEdge_iff
#print axioms actualBookCoordinates_labelledSegment_image
end CannasHarness.Chapter28ActualBookCoordinateFaceTransport
