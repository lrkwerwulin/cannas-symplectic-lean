import CannasHarness.Chapter29LiteralBookAuthorDiskClutchingFibers

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorDiskClutchingQuotient
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookPhaseDiskRadialMesh
open CannasHarness.Chapter29LiteralBookAuthorDiskClutchingParameters
open CannasHarness.Chapter29LiteralBookAuthorDiskClutchingFibers

local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

/-- The quotient of the concrete disjoint union by the specified
literal seam generators, with its quotient topology. -/
abbrev BookAuthorClutchedDisks : Type := Quot bookAuthorDiskGlue

def bookAuthorClutchedDiskMk (a : BookAuthorDisjointDisks) : BookAuthorClutchedDisks :=
  Quot.mk bookAuthorDiskGlue a

def bookAuthorClutchedDiskEval : BookAuthorClutchedDisks → BookAuthorIntervalLevel :=
  Quot.lift bookAuthorDisjointDisksEval (fun _ _ h => bookAuthorDiskGlue_sound h)

theorem bookAuthorClutchedDiskEval_continuous : Continuous bookAuthorClutchedDiskEval :=
  continuous_quot_lift _ bookAuthorDisjointDisksEval_continuous

theorem bookAuthorClutchedDiskMk_eq_iff_eval (a b : BookAuthorDisjointDisks) :
    bookAuthorClutchedDiskMk a = bookAuthorClutchedDiskMk b ↔
      bookAuthorDisjointDisksEval a = bookAuthorDisjointDisksEval b := by
  constructor
  · intro h
    exact congrArg bookAuthorClutchedDiskEval h
  · intro h
    rcases (bookAuthorDisjointDisksEval_eq_iff a b).mp h with (rfl | hf | hb)
    · rfl
    · exact Quot.sound hf
    · exact (Quot.sound hb).symm

theorem bookAuthorClutchedDiskEval_bijective : Bijective bookAuthorClutchedDiskEval := by
  constructor
  · intro x y
    refine Quot.inductionOn x ?_
    intro a
    refine Quot.inductionOn y ?_
    intro b h
    exact (bookAuthorClutchedDiskMk_eq_iff_eval a b).mpr h
  · intro w
    obtain ⟨a,ha⟩ := bookAuthorDisjointDisksEval_surjective w
    exact ⟨bookAuthorClutchedDiskMk a,ha⟩

/-- The actual gluing quotient is homeomorphic to the unchanged
literal author level, not just bijective on points. -/
def bookAuthorClutchedDiskHomeomorph : BookAuthorClutchedDisks ≃ₜ BookAuthorIntervalLevel := by
  letI : CompactSpace BookUnitPhase := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  letI : CompactSpace BookClosedComplexDisk :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  exact (show Continuous (Equiv.ofBijective bookAuthorClutchedDiskEval bookAuthorClutchedDiskEval_bijective)
    from bookAuthorClutchedDiskEval_continuous).homeoOfEquivCompactToT2

theorem bookAuthorClutchedDiskHomeomorph_north (a : BookAuthorDiskProduct) :
    bookAuthorClutchedDiskHomeomorph (bookAuthorClutchedDiskMk (Sum.inl a)) = bookAuthorDiskEval false a :=
  rfl

theorem bookAuthorClutchedDiskHomeomorph_south (a : BookAuthorDiskProduct) :
    bookAuthorClutchedDiskHomeomorph (bookAuthorClutchedDiskMk (Sum.inr a)) = bookAuthorDiskEval true a :=
  rfl

/-- The literal physical base is read in each of the two disk
coordinates and descends through the same seam. -/
def bookAuthorClutchedDiskProjection : BookAuthorClutchedDisks → BookRoundSphere :=
  Quot.lift bookAuthorDisjointDisksBase (fun a b hab => by
    rw [← bookAuthorDisjointDisksEval_base a,← bookAuthorDisjointDisksEval_base b,
      bookAuthorDiskGlue_sound hab])

theorem bookAuthorClutchedDiskProjection_north (a : BookAuthorDiskProduct) :
    bookAuthorClutchedDiskProjection (bookAuthorClutchedDiskMk (Sum.inl a)) =
      bookAuthorDiskBase false a.2 := rfl

theorem bookAuthorClutchedDiskProjection_south (a : BookAuthorDiskProduct) :
    bookAuthorClutchedDiskProjection (bookAuthorClutchedDiskMk (Sum.inr a)) =
      bookAuthorDiskBase true a.2 := rfl

theorem bookAuthorClutchedDiskHomeomorph_over_originalSphere (q : BookAuthorClutchedDisks) :
    bookAuthorNativeProjection (bookAuthorClutchedDiskHomeomorph q) = bookAuthorClutchedDiskProjection q :=
  Quot.inductionOn q bookAuthorDisjointDisksEval_base

theorem bookAuthorClutchedDiskProjection_continuous : Continuous bookAuthorClutchedDiskProjection :=
  (bookAuthorNativeProjection_contMDiff.continuous.comp bookAuthorClutchedDiskHomeomorph.continuous).congr
    bookAuthorClutchedDiskHomeomorph_over_originalSphere

#print axioms bookAuthorClutchedDiskEval_continuous
#print axioms bookAuthorClutchedDiskMk_eq_iff_eval
#print axioms bookAuthorClutchedDiskEval_bijective
#print axioms bookAuthorClutchedDiskHomeomorph
#print axioms bookAuthorClutchedDiskHomeomorph_north
#print axioms bookAuthorClutchedDiskHomeomorph_south
#print axioms bookAuthorClutchedDiskProjection_north
#print axioms bookAuthorClutchedDiskProjection_south
#print axioms bookAuthorClutchedDiskHomeomorph_over_originalSphere
#print axioms bookAuthorClutchedDiskProjection_continuous
end CannasHarness.Chapter29LiteralBookAuthorDiskClutchingQuotient
