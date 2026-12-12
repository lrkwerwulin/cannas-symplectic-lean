import CannasHarness.Chapter28RawGlobalIntegralHalfspaceGerm
import CannasHarness.Chapter28ActualFiniteHalfspaceGlobalization

/-! RAW original toric moment image has an ACTUAL FINITE real
halfspace presentation. Selected nonzero normals retain their actual
original-G injective unit-period-circle/native-tangent certificates.
Compact H-polytope is defined explicitly as compact convex finite
halfspace intersection; no ambient Z-basis extension or V-hull theorem
is silently built into this statement. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28RawOriginalFiniteMomentHalfspaces
open CannasHarness.Smooth
open CannasHarness.Chapter28RawToricSliceComplexSupport
open CannasHarness.Chapter28RawBookLocalIntegralMomentCone
open CannasHarness.Chapter28ActualOriginalOrbitTopology
open CannasHarness.Chapter28OriginalLocalMomentOrbitFibers
open CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates
open CannasHarness.Chapter28ContinuousIntegralMomentSection
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28OriginalIntegralMomentConeGerm
open CannasHarness.Chapter28MomentMatchingOriginalNeighborhood
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
local notation "ID" => 𝓘(ℝ,D)
variable (psi : SmoothAction D G E M) (eta : SymplecticForm E M)
  (mu : M→D→L[ℝ]ℝ) (ht : IsSymplecticToric psi eta mu) (p : M)
local notation "B" => ActualOriginalOrbitSpace psi
local notation "pr" => actualOriginalOrbitProjection psi
local notation "f" => actualOriginalOrbitMoment psi mu (originalToric_moment_invariant psi eta mu ht)


open CannasHarness.Chapter28OriginalFiniteConvexImageCover
open CannasHarness.Chapter28CompactConvexChartShrink

open CannasHarness.Chapter28OriginalCompactConvexPatches
open CannasHarness.Chapter28CompactConvexPatchGlobalization


open CannasHarness.Chapter28RawOriginalGlobalMomentConvexity
open CannasHarness.Chapter28NativeAmbientUnitCircleDirections
open CannasHarness.Chapter28ActualGlobalLocalConeGerm
open CannasHarness.Chapter28ActualNativePeriodLattice
open CannasHarness.Chapter28NativeHermitianModelCopy
open CannasHarness.Chapter28ActualHermitianUnitarySlice
open CannasHarness.Chapter28RawCanonicalOrbitFiber


open CannasHarness.Chapter28RawGlobalIntegralHalfspaceGerm
open CannasHarness.Chapter28ActualFiniteHalfspaceGlobalization
omit [T2Space G] [ConnectedSpace G] in
include ht in
theorem exists_actual_original_finite_moment_halfspaces :
    Nonempty (FiniteHalfspacePresentation (Set.range mu)
      (fun b : D ↦ Nonempty (NativeUnitPeriodCircleDirection (G := G) b))) := by
  apply exists_actual_finite_halfspace_presentation (Set.range mu)
    (isCompact_range ht.moment_map.smooth.continuous)
    (actual_original_global_orbit_moment_injective_convex psi eta mu ht).2 (Set.range_nonempty mu)
  intro x hx
  obtain ⟨p0,rfl⟩ := hx
  exact actual_original_GLOBAL_integral_halfspace_germ psi eta mu ht p0

def actualOriginalFiniteMomentHalfspaces :
    FiniteHalfspacePresentation (Set.range mu)
      (fun b : D ↦ Nonempty (NativeUnitPeriodCircleDirection (G := G) b)) :=
  Classical.choice (exists_actual_original_finite_moment_halfspaces psi eta mu ht)

omit [T2Space G] [ConnectedSpace G] in
theorem actualOriginalFiniteMomentHalfspaces_carrier :
    Set.range mu={v : D→L[ℝ]ℝ | ∀i,v ((actualOriginalFiniteMomentHalfspaces psi eta mu ht).normal i)≤
      (actualOriginalFiniteMomentHalfspaces psi eta mu ht).bound i} :=
  (actualOriginalFiniteMomentHalfspaces psi eta mu ht).carrier_eq

omit [T2Space G] [ConnectedSpace G] in
theorem actualOriginalFiniteMomentHalfspaces_native_circle
    (i : Fin (actualOriginalFiniteMomentHalfspaces psi eta mu ht).count) :
    Nonempty (NativeUnitPeriodCircleDirection (G := G)
      ((actualOriginalFiniteMomentHalfspaces psi eta mu ht).normal i)) :=
  (actualOriginalFiniteMomentHalfspaces psi eta mu ht).normal_good i

omit [T2Space G] [ConnectedSpace G] in
theorem actualOriginalFiniteMomentHalfspaces_normal_ne_zero
    (i : Fin (actualOriginalFiniteMomentHalfspaces psi eta mu ht).count) :
    (actualOriginalFiniteMomentHalfspaces psi eta mu ht).normal i≠0 := by
  obtain ⟨c⟩ := actualOriginalFiniteMomentHalfspaces_native_circle psi eta mu ht i
  exact c.nonzero

omit [T2Space G] [ConnectedSpace G] in
include ht in
/-- Literal compact convex FINITE-H-description. No mathematical
ambiguity: CompactHalfspacePolytope is explicitly the H-definition,
not an unproved finite-vertex-hull or Delzant lattice assertion. -/
theorem actual_original_moment_image_compact_halfspace_polytope :
    CompactHalfspacePolytope (Set.range mu) := by
  let F := actualOriginalFiniteMomentHalfspaces psi eta mu ht
  let F0 : FiniteHalfspacePresentation (Set.range mu) (fun _ ↦ True) := {
    count := F.count,normal := F.normal,bound := F.bound,
    normal_good := fun _ ↦ trivial,carrier_eq := F.carrier_eq}
  exact ⟨isCompact_range ht.moment_map.smooth.continuous,
    (actual_original_global_orbit_moment_injective_convex psi eta mu ht).2,⟨F0⟩⟩

end CannasHarness.Chapter28RawOriginalFiniteMomentHalfspaces
