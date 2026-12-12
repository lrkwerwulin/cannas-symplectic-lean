import CannasHarness.Chapter28RawBookGlobalFiniteMomentOrbits
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Each connected component of an actual GLOBAL original moment
level is precisely one genuine original-G orbit. Components are clopen;
global connectedness of the whole level remains a separate open goal. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28OriginalGlobalMomentComponents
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


open CannasHarness.Chapter28RawBookLocalMomentOrbitCoordinates
open CannasHarness.Chapter28CompactLocallyInjectiveFibers

open CannasHarness.Chapter28RawBookGlobalFiniteMomentOrbits
variable (lambda : D→L[ℝ]ℝ)
abbrev OriginalMomentLevel := {x : M | mu x=lambda}
abbrev OriginalOrbitMomentLevel := {q : B | f q=lambda}
local notation "Level" => OriginalMomentLevel mu lambda
local notation "OLevel" => OriginalOrbitMomentLevel psi eta mu ht lambda

def originalMomentLevelProjection (x : Level) : OLevel := ⟨pr x.val,x.property⟩
local notation "piL" => originalMomentLevelProjection psi eta mu ht lambda

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] [T2Space G] [CompactSpace G] [ConnectedSpace G] [T2Space M] in
theorem originalMomentLevelProjection_continuous : Continuous piL :=
  ((actualOriginalOrbitProjection_continuous psi).comp continuous_subtype_val).subtype_mk _

omit [T2Space G] [ConnectedSpace G] in
include ht in
theorem originalOrbitMomentLevel_discrete : DiscreteTopology OLevel :=
  (original_global_orbit_moment_fiber_discrete psi eta mu ht lambda).to_subtype

omit [T2Space G] in
include ht in
/-- Actual GLOBAL original level component is one original G orbit.
This does not say the entire level is connected. -/
theorem original_global_moment_component_iff_orbit (x y : Level) :
    y∈connectedComponent x ↔ ∃g : G,psi.action g x.val=y.val := by
  letI : DiscreteTopology OLevel := originalOrbitMomentLevel_discrete psi eta mu ht lambda
  constructor
  · intro hy
    have hImage := (originalMomentLevelProjection_continuous psi eta mu ht lambda).image_connectedComponent_eq_singleton x
    have he : piL y=piL x := mem_singleton_iff.mp (hImage ▸ (mem_image_of_mem piL hy))
    exact (actualOriginalOrbitProjection_eq_iff psi x.val y.val).mp (congrArg Subtype.val he).symm
  · rintro ⟨g,hg⟩
    let orbit : G→Level := fun a ↦ ⟨psi.action a x.val,
      (originalToric_moment_invariant psi eta mu ht a x.val).trans x.property⟩
    have hc : Continuous orbit :=
      (psi.smooth.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
    have hx : x∈Set.range orbit := ⟨1,Subtype.ext (psi.one x.val)⟩
    have hy : y∈Set.range orbit := ⟨g,Subtype.ext hg⟩
    exact (isConnected_range hc).subset_connectedComponent hx hy

omit [T2Space G] in
include ht in
theorem original_global_moment_component_isClopen (x : Level) : IsClopen (connectedComponent x) := by
  letI : DiscreteTopology OLevel := originalOrbitMomentLevel_discrete psi eta mu ht lambda
  have he : connectedComponent x=piL ⁻¹' {piL x} := by
    ext y
    rw [original_global_moment_component_iff_orbit psi eta mu ht lambda x y]
    change (∃g : G,psi.action g x.val=y.val) ↔ piL y=piL x
    rw [← actualOriginalOrbitProjection_eq_iff psi x.val y.val]
    exact ⟨fun h ↦ Subtype.ext h.symm,fun h ↦ (congrArg Subtype.val h).symm⟩
  rw [he]
  exact ⟨isClosed_singleton.preimage (originalMomentLevelProjection_continuous psi eta mu ht lambda),
    isOpen_discrete _ |>.preimage (originalMomentLevelProjection_continuous psi eta mu ht lambda)⟩

omit [T2Space G] [ConnectedSpace G] in
include ht in
/-- Precisely identifies the remaining GLOBAL connected-level premise;
it is NOT silently supplied by the local convex charts. -/
theorem original_global_moment_single_orbit_of_preconnected_level
    [PreconnectedSpace Level] (x y : Level) : ∃g : G,psi.action g x.val=y.val := by
  letI : DiscreteTopology OLevel := originalOrbitMomentLevel_discrete psi eta mu ht lambda
  have he : piL x=piL y := PreconnectedSpace.constant inferInstance
    (originalMomentLevelProjection_continuous psi eta mu ht lambda)
  exact (actualOriginalOrbitProjection_eq_iff psi x.val y.val).mp (congrArg Subtype.val he)

end CannasHarness.Chapter28OriginalGlobalMomentComponents
