import CannasHarness.Chapter28ActualBookHistoricalVectorIncidence
import CannasHarness.Chapter28ActualBookHistoricalPeriodReadout

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.RawActualBookVectorIncidenceHistoricalInterface
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28ActualBookCovectorEdgeDuality
open CannasHarness.Chapter28ActualBookFiniteHIncidentEdgeMark
open CannasHarness.Chapter28ActualBookHistoricalVectorIncidence
open CannasHarness.Chapter28ActualBookHistoricalPeriodReadout
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound

variable {n : ℕ} {M : Type}
local notation "K" => Fin n
local notation "R" => RealEdgeVector n
local notation "Z" => IntegerEdgeVector n
local notation "W" => (R →L[ℝ] ℝ)
local notation "C" => actualBookMomentCoordinates n
local notation "D" => CircleProductModel K
local notation "G" => (K → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace K

/-- The historical vector input is displayed without the new
interface name: true vector extreme whole segments, a pointwise
original marking, distinct endpoints, and literal same lengths. -/
theorem raw_book_covector_incidence_gives_old_vector_tuple
    (X : Set W) (hFin : X.Finite) (hNe : X.Nonempty)
    (hEdges : ∀ p ∈ (convexHull ℝ X).extremePoints ℝ,
      ∃ (B : Basis K ℤ Z) (len : K → ℝ), ActualBookFiniteHCompleteIntegerIncidence (convexHull ℝ X) p B len) :
    let Y := C '' X
    Y.Finite ∧ (convexHull ℝ Y).Nonempty ∧
      ∃ (B : ↥((convexHull ℝ Y).extremePoints ℝ) → Basis K ℤ Z)
        (len : ↥((convexHull ℝ Y).extremePoints ℝ) → K → ℝ),
        (∀ p i, 0 < len p i) ∧ ∀ (p : ↥((convexHull ℝ Y).extremePoints ℝ)) (F : Set R),
          (IsExtreme ℝ (convexHull ℝ Y) F ∧
            (∃ a b : R, a ≠ b ∧ F = segment ℝ a b) ∧ p.val ∈ F) ↔
          ∃ i : K, F = segment ℝ p.val (p.val + len p i • actualIntegerVectorCast (B p i)) :=
  exists_actualBookCoordinates_historicalVectorInput X hFin hNe hEdges

/-- Literal period-one path and old dot pairing, together with
the old vector range, imply the exact current book range. The
moment map is the same original function, not a possible choice. -/
theorem raw_literal_stock_vector_readout_identifies_covector_hull
    (X : Set W) (μ : M → V) (m : M → R)
    (hPair : ∀ (x : M) (v : R), μ x
      ((mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) (fun (t : ℝ) (i : K) ↦ Circle.exp (2 * Real.pi * t * v i)) 0 :
        ℝ →L[ℝ] D) (1 : ℝ)) = ∑ i : K, m x i * v i)
    (hRange : range m = convexHull ℝ (C '' X)) :
    range (actualOriginalActiveFaceMoment μ) = convexHull ℝ X := by
  let γ (v : R) (t : ℝ) (i : K) := Circle.exp (2 * Real.pi * t * v i)
  have hM := actualOriginalHistoricalMomentPairing_identifies_vectorReadout γ (fun _ _ _ ↦ rfl) μ m hPair
  exact (actualOriginalBookVectorRange_eq_hull_iff μ X).mp (hM ▸ hRange)

/-- The assumed exact Chapter 27 form of original connectedness
is sufficient for the preconnectedness needed by both native
and vector-coordinate comparison interfaces. -/
theorem raw_actual_native_connected_type_binds_both_fiber_readouts [TopologicalSpace M]
    (μ : M → V)
    (h27 : ∀ η ∈ range μ, IsConnected (μ ⁻¹' ({η} : Set V))) :
    (∀ η ∈ range μ, IsPreconnected (μ ⁻¹' ({η} : Set V))) ∧
      (∀ η ∈ range (actualOriginalBookMomentVectorReadout μ),
        IsPreconnected ((actualOriginalBookMomentVectorReadout μ) ⁻¹' ({η} : Set R))) :=
  actualOriginalNativeAttainedConnectedFibers_supply_comparison μ h27

#print axioms raw_book_covector_incidence_gives_old_vector_tuple
#print axioms raw_literal_stock_vector_readout_identifies_covector_hull
#print axioms raw_actual_native_connected_type_binds_both_fiber_readouts
end CannasHarness.RawActualBookVectorIncidenceHistoricalInterface
