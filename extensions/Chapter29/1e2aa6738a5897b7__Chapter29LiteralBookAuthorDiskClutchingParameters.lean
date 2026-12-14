import CannasHarness.Chapter29LiteralBookAuthorClosedHemisphereProducts

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2100000
noncomputable section

open Set Function Topology Complex ComplexConjugate
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorDiskClutchingParameters
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhysicalLatitude
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorSphereProjectionProduct
open CannasHarness.Chapter29LiteralBookAuthorSpherePhaseProductDiffeomorph
open CannasHarness.Chapter29LiteralBookAuthorSpherePhaseProductPeriod
open CannasHarness.Chapter29LiteralBookAuthorSphereDiagonalClock
open CannasHarness.Chapter29LiteralBookSpherePhysicalClutchingOverlap
open CannasHarness.Chapter29LiteralBookAuthorSphereActualClutching
open CannasHarness.Chapter29LiteralBookAuthorSphereEquatorClutching
open CannasHarness.Chapter29LiteralBookPhaseDiskRadialMesh
open CannasHarness.Chapter29LiteralBookPhysicalHemisphereDisk
open CannasHarness.Chapter29LiteralBookAuthorClosedHemisphereProducts

local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

abbrev BookAuthorDiskProduct := BookUnitPhase × BookClosedComplexDisk

/-- The native original phase product over each closed hemisphere,
now read in its literal stereographic closed unit disk. -/
def bookAuthorDiskProductHomeomorph (b : Bool) :
    BookAuthorDiskProduct ≃ₜ BookAuthorClosedHemisphereLevel b :=
  ((Homeomorph.refl BookUnitPhase).prodCongr (bookPhysicalHemisphereDiskHomeomorph b).symm).trans
    (bookAuthorClosedHemisphereProductHomeomorph b)

def bookAuthorDiskBase (b : Bool) (z : BookClosedComplexDisk) : BookRoundSphere :=
  ((bookPhysicalHemisphereDiskHomeomorph b).symm z).val

theorem bookAuthorDiskBase_injective (b : Bool) : Injective (bookAuthorDiskBase b) :=
  fun _ _ h => (bookPhysicalHemisphereDiskHomeomorph b).symm.injective (Subtype.ext h)

def bookAuthorDiskEval (b : Bool) (q : BookAuthorDiskProduct) : BookAuthorIntervalLevel :=
  (bookAuthorDiskProductHomeomorph b q).val

theorem bookAuthorDiskEval_continuous (b : Bool) : Continuous (bookAuthorDiskEval b) :=
  continuous_subtype_val.comp (bookAuthorDiskProductHomeomorph b).continuous

theorem bookAuthorDiskEval_injective (b : Bool) : Injective (bookAuthorDiskEval b) :=
  fun _ _ h => (bookAuthorDiskProductHomeomorph b).injective (Subtype.ext h)

theorem bookAuthorDiskEval_base (b : Bool) (q : BookAuthorDiskProduct) :
    bookAuthorNativeProjection (bookAuthorDiskEval b q) = bookAuthorDiskBase b q.2 :=
  bookAuthorClosedHemisphereParameter_base b (q.1,(bookPhysicalHemisphereDiskHomeomorph b).symm q.2)

theorem bookAuthorDiskEval_base_mem (b : Bool) (q : BookAuthorDiskProduct) :
    bookAuthorNativeProjection (bookAuthorDiskEval b q) ∈ bookPhysicalHemisphereSet b :=
  (bookAuthorDiskProductHomeomorph b q).property

theorem bookAuthorDiskEval_diagonal (b : Bool) (v : BookUnitPhase) (q : BookAuthorDiskProduct) :
    (bookAuthorDiskEval b (bookGeometricPhaseProduct v q.1,q.2)).val =
      v.val • (bookAuthorDiskEval b q).val :=
  bookAuthorSpherePhaseProductDiffeomorph_diagonal b v
    (bookAuthorClosedHemisphereOpenInput b (q.1,(bookPhysicalHemisphereDiskHomeomorph b).symm q.2))

theorem bookAuthorDiskEval_period (b : Bool) (t : ℝ) (q : BookAuthorDiskProduct) :
    bookAuthorDiskEval b (bookGeometricPhaseProduct (bookSpherePeriodPhase t) q.1,q.2) =
      bookAuthorDiagonalPeriodOrbit (bookAuthorDiskEval b q) t :=
  bookAuthorClosedHemisphereParameter_period b t (q.1,(bookPhysicalHemisphereDiskHomeomorph b).symm q.2)

/-- The unit boundary parametrized by the same physical equator in
the north coordinate and in the oppositely oriented south coordinate. -/
def bookAuthorDiskBoundary (b : Bool) (u : BookUnitPhase) : BookClosedComplexDisk :=
  bookPhysicalHemisphereDiskHomeomorph b
    (bookPhysicalEquatorHemisphere b (bookPhysicalLatitudeMap bookAuthorEquator_zero_mem u))

theorem bookAuthorDiskBoundary_north_val (u : BookUnitPhase) :
    (bookAuthorDiskBoundary false u).val = u.val :=
  bookAuthorSphereEquator_north_ratio u

theorem bookAuthorDiskBoundary_south_val (u : BookUnitPhase) :
    (bookAuthorDiskBoundary true u).val = conj u.val :=
  bookAuthorSphereEquator_south_ratio u

theorem bookAuthorDiskBoundary_base (b : Bool) (u : BookUnitPhase) :
    bookAuthorDiskBase b (bookAuthorDiskBoundary b u) = (bookAuthorSphereEquatorOverOverlap u).val := by
  unfold bookAuthorDiskBase bookAuthorDiskBoundary
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem bookAuthorDiskBoundary_range (b : Bool) :
    range (bookAuthorDiskBoundary b) = {z : BookClosedComplexDisk | ‖z.val‖ = 1} := by
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    change ‖(bookAuthorDiskBoundary b u).val‖ = 1
    cases b
    · rw [bookAuthorDiskBoundary_north_val,bookPhase_norm]
    · rw [bookAuthorDiskBoundary_south_val,Complex.norm_conj,bookPhase_norm]
  · intro hz
    change ‖z.val‖ = 1 at hz
    cases b
    · refine ⟨bookPhasePoint z.val hz,Subtype.ext ?_⟩
      exact bookAuthorDiskBoundary_north_val (bookPhasePoint z.val hz)
    · let u := bookPhasePoint (conj z.val) (by rw [Complex.norm_conj,hz])
      refine ⟨u,Subtype.ext ?_⟩
      rw [bookAuthorDiskBoundary_south_val]
      change conj (conj z.val) = z.val
      exact Complex.conj_conj _

theorem bookAuthorDiskEval_boundary_actual (b : Bool) (v u : BookUnitPhase) :
    bookAuthorDiskEval b (v,bookAuthorDiskBoundary b u) =
      (bookAuthorSpherePhaseProductDiffeomorph b
        (v,bookAuthorSphereOverlapPoint b (bookAuthorSphereEquatorOverOverlap u))).val := by
  change (bookAuthorSpherePhaseProductDiffeomorph b
    (v,bookPhysicalHemisphereChartPoint b ((bookPhysicalHemisphereDiskHomeomorph b).symm
      (bookAuthorDiskBoundary b u)))).val = _
  unfold bookAuthorDiskBoundary
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- Both sides are the same original w, with the actual opposite
coordinate and pivot phase. No independent boundary is attached. -/
theorem bookAuthorDiskEval_boundary_clutch (b : Bool) (v u : BookUnitPhase) :
    bookAuthorDiskEval b (v,bookAuthorDiskBoundary b u) =
      bookAuthorDiskEval (!b)
        (bookGeometricPhaseProduct v (bookAuthorSphereClutchingCoefficient b (bookAuthorSphereEquatorOverOverlap u)),
          bookAuthorDiskBoundary (!b) u) := by
  rw [bookAuthorDiskEval_boundary_actual,bookAuthorDiskEval_boundary_actual]
  let q : BookAuthorSphereClutchingProduct := (v,bookAuthorSphereEquatorOverOverlap u)
  let W := bookAuthorSphereClutchingActualLevelPoint b q
  have h := bookAuthorSphereActualClutching b q
  have hh := congrArg (fun x : BookAuthorPhaseSphereProduct (!b) =>
    (bookAuthorSpherePhaseProductDiffeomorph (!b) x).val) h
  change (bookAuthorSpherePhaseProductDiffeomorph (!b)
    ((bookAuthorSpherePhaseProductDiffeomorph (!b)).symm W)).val = _ at hh
  have he : bookAuthorSpherePhaseProductDiffeomorph (!b)
      ((bookAuthorSpherePhaseProductDiffeomorph (!b)).symm W) = W :=
    (bookAuthorSpherePhaseProductDiffeomorph (!b)).toEquiv.apply_symm_apply W
  rw [he] at hh
  exact hh

theorem bookAuthorDiskEval_boundary_forward (v u : BookUnitPhase) :
    bookAuthorDiskEval false (v,bookAuthorDiskBoundary false u) =
      bookAuthorDiskEval true (bookGeometricPhaseProduct v u,bookAuthorDiskBoundary true u) := by
  simpa only [Bool.not_false,bookAuthorSphereEquator_clutching_forward] using
    bookAuthorDiskEval_boundary_clutch false v u

/-- The actual normalizations give weight +1 north to south and -1
in reverse for a period-one physical equator phase. -/
theorem bookAuthorDiskEval_boundary_clock (b : Bool) (v : BookUnitPhase) (t : ℝ) :
    bookAuthorDiskEval b (v,bookAuthorDiskBoundary b (bookSpherePeriodPhase t)) =
      bookAuthorDiskEval (!b)
       (bookGeometricPhaseProduct v (bookSpherePeriodPhase (if b then -t else t)),
        bookAuthorDiskBoundary (!b) (bookSpherePeriodPhase t)) := by
  cases b
  · exact bookAuthorDiskEval_boundary_forward v (bookSpherePeriodPhase t)
  · simpa only [Bool.not_true,if_true,bookAuthorSphereEquator_reverse_clock] using
      bookAuthorDiskEval_boundary_clutch true v (bookSpherePeriodPhase t)

#print axioms bookAuthorDiskProductHomeomorph
#print axioms bookAuthorDiskEval_continuous
#print axioms bookAuthorDiskEval_injective
#print axioms bookAuthorDiskEval_base
#print axioms bookAuthorDiskEval_diagonal
#print axioms bookAuthorDiskEval_period
#print axioms bookAuthorDiskBoundary_north_val
#print axioms bookAuthorDiskBoundary_south_val
#print axioms bookAuthorDiskBoundary_base
#print axioms bookAuthorDiskBoundary_range
#print axioms bookAuthorDiskEval_boundary_actual
#print axioms bookAuthorDiskEval_boundary_clutch
#print axioms bookAuthorDiskEval_boundary_forward
#print axioms bookAuthorDiskEval_boundary_clock
end CannasHarness.Chapter29LiteralBookAuthorDiskClutchingParameters
