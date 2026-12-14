import CannasHarness.Chapter28ActualBookNearestPointSeparation
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11500000
noncomputable section

open Set
namespace CannasHarness.Chapter28ActualBookFiniteVOtherHullHeight
open CannasHarness.Chapter28ActualBookCovectorEdgeDuality
open CannasHarness.Chapter28ActualBookCoordinateSquaredDistance
open CannasHarness.Chapter28ActualBookNearestPointSeparation

variable {n : ℕ}
local notation "K" => Fin n
local notation "R" => (K → ℝ)
local notation "V" => (R →L[ℝ] ℝ)
local notation "c" => actualBookMomentCoordinates n
local notation "D" => actualBookCoordinateSquaredDistance

/-- On the same physical coordinates, negate the nearest-point
support evaluation to read strictly *inward* from the true vertex. -/
def actualBookOtherHullInwardRead (q r : V) : V →L[ℝ] ℝ :=
  -(ContinuousLinearMap.apply ℝ ℝ (c (q-r)))

private theorem original_vertex_outside_other_hull (X : Set V) (q : V)
    (hq : q ∈ (convexHull ℝ X).extremePoints ℝ) : q ∉ convexHull ℝ (X\{q}) := by
  have hn := ((convex_convexHull ℝ X).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hq).2
  intro h
  have hSub : X\{q} ⊆ (convexHull ℝ X)\{q} :=
    fun x hx ↦ ⟨subset_convexHull ℝ X hx.1,hx.2⟩
  exact hn (convexHull_mono hSub h)

/-- The inward height is obtained from an actual nearest point of
the convex hull of the other original vertices. Its uniform positive
margin on this actual smaller hull is the exact squared distance. -/
theorem exists_actualBookOtherHull_nearest_inward_height (X : Set V) (hFin : X.Finite)
    (q : V) (hq : q ∈ (convexHull ℝ X).extremePoints ℝ) (hOther : (X\{q}).Nonempty) :
    ∃ r ∈ convexHull ℝ (X\{q}), IsMinOn (D q) (convexHull ℝ (X\{q})) r ∧
      0 < D q r ∧ ∀ x ∈ convexHull ℝ (X\{q}),
        D q r ≤ actualBookOtherHullInwardRead q r (x-q) := by
  let C := convexHull ℝ (X\{q})
  have hc : IsCompact C := (hFin.sdiff : (X\{q}).Finite).isCompact_convexHull ℝ
  have hn : C.Nonempty := hOther.mono (subset_convexHull ℝ (X\{q}))
  have hC : Convex ℝ C := convex_convexHull ℝ (X\{q})
  obtain ⟨r,hr,hMin,hSup,hPos,hGap⟩ :=
    exists_actualBookNearestPoint_strict_separation hc hn hC q (original_vertex_outside_other_hull X q hq)
  refine ⟨r,hr,hMin,hPos,fun x hx ↦ ?_⟩
  have hx' := hSup x hx
  rw [←hGap]
  change q (c (q-r))-r (c (q-r)) ≤ -(x (c (q-r))-q (c (q-r)))
  linarith only [hx']

/-- No halfspace or prescribed vertex height is an input. The
empty other-vertex case is covered without requiring a spurious
nonzero linear map in rank zero. -/
theorem exists_actualBookFiniteV_vertexHeight (X : Set V) (hFin : X.Finite)
    (q : V) (hq : q ∈ (convexHull ℝ X).extremePoints ℝ) :
    ∃ h : V →L[ℝ] ℝ, ∀ v ∈ X\{q}, 0 < h (v-q) := by
  by_cases hOther : (X\{q}).Nonempty
  · obtain ⟨r,_,_,hPos,hUniform⟩ := exists_actualBookOtherHull_nearest_inward_height X hFin q hq hOther
    exact ⟨actualBookOtherHullInwardRead q r,fun v hv ↦
      hPos.trans_le (hUniform v (subset_convexHull ℝ (X\{q}) hv))⟩
  · exact ⟨0,fun v hv ↦ (hOther ⟨v,hv⟩).elim⟩

#print axioms exists_actualBookOtherHull_nearest_inward_height
#print axioms exists_actualBookFiniteV_vertexHeight
end CannasHarness.Chapter28ActualBookFiniteVOtherHullHeight
