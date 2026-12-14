import CannasHarness.Chapter29LiteralBookAuthorDiskClutchingPhaseAction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section

open Set Function Topology Complex ComplexConjugate
namespace CannasHarness.RawChapter29LiteralBookAuthorDiskGluing
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorSphereDiagonalClock
open CannasHarness.Chapter29LiteralBookAuthorClosedHemisphereProducts
open CannasHarness.Chapter29LiteralBookAuthorDiskClutchingParameters
open CannasHarness.Chapter29LiteralBookAuthorDiskClutchingFibers
open CannasHarness.Chapter29LiteralBookAuthorDiskClutchingQuotient
open CannasHarness.Chapter29LiteralBookAuthorDiskClutchingPhaseAction

theorem rawClosedHemispherePhaseProductOver (b : Bool) (q : BookAuthorClosedHemisphereProduct b) :
    bookAuthorNativeProjection (bookAuthorClosedHemisphereProductHomeomorph b q).val = q.2.val :=
  bookAuthorClosedHemisphereParameter_base b q

theorem rawTrueNorthernAndSouthernBoundary (u : BookUnitPhase) :
    (bookAuthorDiskBoundary false u).val = u.val ∧
      (bookAuthorDiskBoundary true u).val = conj u.val :=
  ⟨bookAuthorDiskBoundary_north_val u,bookAuthorDiskBoundary_south_val u⟩

theorem rawGenuineForwardWeight (v : BookUnitPhase) (t : ℝ) :
    bookAuthorClutchedDiskMk (Sum.inl (v,bookAuthorDiskBoundary false (bookSpherePeriodPhase t))) =
      bookAuthorClutchedDiskMk (Sum.inr (bookGeometricPhaseProduct v (bookSpherePeriodPhase t),
        bookAuthorDiskBoundary true (bookSpherePeriodPhase t))) :=
  bookAuthorClutchedDiskBoundary_clock false v t

theorem rawGenuineReverseWeight (v : BookUnitPhase) (t : ℝ) :
    bookAuthorClutchedDiskMk (Sum.inr (v,bookAuthorDiskBoundary true (bookSpherePeriodPhase t))) =
      bookAuthorClutchedDiskMk (Sum.inl (bookGeometricPhaseProduct v (bookSpherePeriodPhase (-t)),
        bookAuthorDiskBoundary false (bookSpherePeriodPhase t))) :=
  bookAuthorClutchedDiskBoundary_clock true v t

theorem rawNoAdditionalCrossFiber (x y : BookAuthorDiskProduct) :
    bookAuthorClutchedDiskMk (Sum.inl x) = bookAuthorClutchedDiskMk (Sum.inr y) ↔
      ∃ v u : BookUnitPhase,
        Sum.inl x = (Sum.inl (v,bookAuthorDiskBoundary false u) : BookAuthorDisjointDisks) ∧
        Sum.inr y = (Sum.inr (bookGeometricPhaseProduct v u,bookAuthorDiskBoundary true u) : BookAuthorDisjointDisks) :=
  (bookAuthorClutchedDiskMk_eq_iff_eval (Sum.inl x) (Sum.inr y)).trans (bookAuthorDiskGlue_cross_iff x y)

theorem rawGluesToOriginalInBothDisks (a b : BookAuthorDiskProduct) :
    bookAuthorClutchedDiskHomeomorph (bookAuthorClutchedDiskMk (Sum.inl a)) = bookAuthorDiskEval false a ∧
      bookAuthorClutchedDiskHomeomorph (bookAuthorClutchedDiskMk (Sum.inr b)) = bookAuthorDiskEval true b :=
  ⟨bookAuthorClutchedDiskHomeomorph_north a,bookAuthorClutchedDiskHomeomorph_south b⟩

theorem rawGluesOverActualPhysicalSphere (q : BookAuthorClutchedDisks) :
    bookAuthorNativeProjection (bookAuthorClutchedDiskHomeomorph q) = bookAuthorClutchedDiskProjection q :=
  bookAuthorClutchedDiskHomeomorph_over_originalSphere q

theorem rawJointPhaseAndPeriodOverActualLevel :
    Continuous (fun p : BookUnitPhase × BookAuthorClutchedDisks => bookAuthorClutchedDiskPhase p.1 p.2) ∧
    ∀ (t : ℝ) (q : BookAuthorClutchedDisks),
      bookAuthorClutchedDiskHomeomorph (bookAuthorClutchedDiskPhase (bookSpherePeriodPhase t) q) =
        bookAuthorDiagonalPeriodOrbit (bookAuthorClutchedDiskHomeomorph q) t :=
  ⟨bookAuthorClutchedDiskPhase_joint_continuous,bookAuthorClutchedDiskHomeomorph_period⟩

theorem rawActualPhaseOnBothComplexAuthorCoordinates (v : BookUnitPhase) (q : BookAuthorClutchedDisks)
    (i : Fin 2) :
    (bookAuthorClutchedDiskHomeomorph (bookAuthorClutchedDiskPhase v q)).val i =
      v.val * (bookAuthorClutchedDiskHomeomorph q).val i :=
  congrArg (fun w => w i) (bookAuthorClutchedDiskHomeomorph_phase_val v q)

#print axioms rawClosedHemispherePhaseProductOver
#print axioms rawTrueNorthernAndSouthernBoundary
#print axioms rawGenuineForwardWeight
#print axioms rawGenuineReverseWeight
#print axioms rawNoAdditionalCrossFiber
#print axioms rawGluesToOriginalInBothDisks
#print axioms rawGluesOverActualPhysicalSphere
#print axioms rawJointPhaseAndPeriodOverActualLevel
#print axioms rawActualPhaseOnBothComplexAuthorCoordinates
end CannasHarness.RawChapter29LiteralBookAuthorDiskGluing
