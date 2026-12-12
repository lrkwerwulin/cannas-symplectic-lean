import CannasHarness.Chapter28OriginalGlobalMomentComponents
import CannasHarness.Chapter28OriginalCompactConvexPatches

/-! Genuine GLOBAL consequence of achieved original local singular
fiber theorem and native quotient compactness: global moment fibers
have finitely many original-G orbits, uniformly bounded in cardinality.
Neither a single orbit nor global fiber connectedness is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.GlobalMomentFiberRouteRawAudit.Book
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
open CannasHarness.Chapter28OriginalGlobalMomentComponents
open CannasHarness.Chapter28OriginalFiniteConvexImageCover
open CannasHarness.Chapter28OriginalCompactConvexPatches
example (lambda : D→L[ℝ]ℝ) : IsDiscrete (f ⁻¹' {lambda}) :=
  original_global_orbit_moment_fiber_discrete psi eta mu ht lambda
example (lambda : D→L[ℝ]ℝ) : (f ⁻¹' {lambda}).Finite :=
  original_global_orbit_moment_fiber_finite psi eta mu ht lambda
example : ∃N : ℕ,∀lambda : D→L[ℝ]ℝ,(f ⁻¹' {lambda}).ncard≤N :=
  exists_original_uniform_global_moment_orbit_bound psi eta mu ht
example (lambda : D→L[ℝ]ℝ) :
  ∃s : Finset M,∀x : M,mu x=lambda ↔ ∃y∈s,∃g : G,psi.action g y=x :=
  exists_original_global_moment_fiber_finite_orbit_representatives psi eta mu ht lambda
variable (lambda : D→L[ℝ]ℝ)
local notation "Level" => OriginalMomentLevel mu lambda
local notation "OLevel" => OriginalOrbitMomentLevel psi eta mu ht lambda
example : Continuous (originalMomentLevelProjection psi eta mu ht lambda) :=
  originalMomentLevelProjection_continuous psi eta mu ht lambda
example : DiscreteTopology OLevel := originalOrbitMomentLevel_discrete psi eta mu ht lambda
example (x y : Level) : y∈connectedComponent x ↔ ∃g : G,psi.action g x.val=y.val :=
  original_global_moment_component_iff_orbit psi eta mu ht lambda x y
example (x : Level) : IsClopen (connectedComponent x) :=
  original_global_moment_component_isClopen psi eta mu ht lambda x
-- Conditional bridge explicitly retains, NOT proves, global connected-level hypothesis.
example [PreconnectedSpace Level] (x y : Level) : ∃g : G,psi.action g x.val=y.val :=
  original_global_moment_single_orbit_of_preconnected_level psi eta mu ht lambda x y
example (q : B) : ∃U : TopologicalSpace.Opens B,q∈U ∧ Convex ℝ (f '' (U : Set B)) ∧ Set.InjOn f U :=
  originalOrbitMoment_locally_convex_image psi eta mu ht q
example : Set.range f=Set.range mu := originalOrbitMoment_range_eq_original psi eta mu ht
example : IsCompact (Set.range mu) ∧ IsConnected (Set.range mu) :=
  actual_original_global_moment_image_compact_connected psi eta mu ht
example : ∃(s : Finset B) (U : B→TopologicalSpace.Opens B),
  (∀q : B,q∈U q ∧ Convex ℝ (f '' (U q : Set B)) ∧ Set.InjOn f (U q)) ∧
  Set.univ⊆⋃q∈s,(U q : Set B) ∧ Set.range mu=⋃q∈s,f '' (U q : Set B) :=
  exists_original_finite_convex_moment_image_cover psi eta mu ht
example (q : B) : ∃K : Set B,IsCompact K ∧ q∈interior K ∧ Convex ℝ (f '' K) ∧ Set.InjOn f K :=
  exists_original_compact_convex_moment_patch psi eta mu ht q
example : ∃(s : Finset B) (K : B→Set B),
  (∀q : B,IsCompact (K q) ∧ q∈interior (K q) ∧ Convex ℝ (f '' K q) ∧ Set.InjOn f (K q)) ∧
  Set.univ⊆⋃q∈s,interior (K q) ∧ Set.range mu=⋃q∈s,f '' K q :=
  exists_original_finite_compact_convex_moment_patch_cover psi eta mu ht
end CannasHarness.GlobalMomentFiberRouteRawAudit.Book
namespace CannasHarness.GlobalMomentFiberRouteRawAudit.General
open CannasHarness.Chapter28CompactLocallyInjectiveFibers
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (f : X→Y) (hLoc : IsLocallyInjective f)
example (y : Y) : IsDiscrete (f ⁻¹' {y}) := actual_fiber_discrete f hLoc y
example [CompactSpace X] [T1Space Y] (hf : Continuous f) (y : Y) :
  (f ⁻¹' {y}).Finite := actual_fiber_finite f hLoc hf y
example [CompactSpace X] : ∃N : ℕ,∀y : Y,(f ⁻¹' {y}).ncard≤N := exists_uniform_fiber_card_bound f hLoc
end CannasHarness.GlobalMomentFiberRouteRawAudit.General
namespace CannasHarness.GlobalMomentFiberRouteRawAudit.Shrink
open CannasHarness.Chapter28CompactConvexChartShrink
variable {X V : Type*} [TopologicalSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (f : X→V) (hf : Continuous f) (p : X) (W : TopologicalSpace.Opens X) (hp : p∈W)
  (C : Set V) (hC : IsClosed C) (hConv : Convex ℝ C) (r : ℝ) (hr : 0<r)
  (e : W ≃ₜ {v : V | v∈C ∧ v∈Metric.ball 0 r})
  (he : ∀q : W,(e q).val=f q.val-f p)
example : ∃K : Set X,IsCompact K ∧ p∈interior K ∧ Convex ℝ (f '' K) ∧ Set.InjOn f K :=
  exists_compact_convex_chart_shrink f hf p W hp C hC hConv r hr e he
end CannasHarness.GlobalMomentFiberRouteRawAudit.Shrink
namespace CannasHarness.GlobalMomentFiberRouteRawAudit.Calibration
-- FINITE fibers and even a uniform bound do not imply one-point fibers.
example : (Set.univ : Set (Fin 2)).Finite := Set.toFinite _
example : ¬Function.Injective (fun _ : Fin 2 ↦ (0 : ℝ)) := by
  intro h
  have he := h (show (0 : ℝ)=0 from rfl) (a₁ := (0 : Fin 2)) (a₂ := (1 : Fin 2))
  norm_num at he
-- A finite union of convex patches is not silently called convex.
example : ¬Convex ℝ ({0,2} : Set ℝ) := by
  intro h
  have hm := h (by simp : (0 : ℝ)∈({0,2} : Set ℝ)) (by simp : (2 : ℝ)∈({0,2} : Set ℝ))
    (by norm_num : (0 : ℝ)≤1/2) (by norm_num : (0 : ℝ)≤1/2) (by norm_num : (1/2 : ℝ)+1/2=1)
  norm_num at hm
end CannasHarness.GlobalMomentFiberRouteRawAudit.Calibration

-- ALL_NEW_AXIOM_AUDITS: production objects, proofs, instances and fields.
#print axioms CannasHarness.Chapter28CompactConvexChartShrink.exists_compact_convex_chart_shrink
#print axioms CannasHarness.Chapter28CompactLocallyInjectiveFibers.actual_fiber_discrete
#print axioms CannasHarness.Chapter28CompactLocallyInjectiveFibers.actual_fiber_finite
#print axioms CannasHarness.Chapter28CompactLocallyInjectiveFibers.exists_uniform_fiber_card_bound
#print axioms CannasHarness.Chapter28OriginalCompactConvexPatches.exists_original_compact_convex_moment_patch
#print axioms CannasHarness.Chapter28OriginalCompactConvexPatches.exists_original_finite_compact_convex_moment_patch_cover
#print axioms CannasHarness.Chapter28OriginalFiniteConvexImageCover.originalOrbitMoment_locally_convex_image
#print axioms CannasHarness.Chapter28OriginalFiniteConvexImageCover.originalOrbitMoment_range_eq_original
#print axioms CannasHarness.Chapter28OriginalFiniteConvexImageCover.exists_original_finite_convex_moment_image_cover
#print axioms CannasHarness.Chapter28OriginalFiniteConvexImageCover.actual_original_global_moment_image_compact_connected
#print axioms CannasHarness.Chapter28OriginalGlobalMomentComponents.originalMomentLevelProjection_continuous
#print axioms CannasHarness.Chapter28OriginalGlobalMomentComponents.originalOrbitMomentLevel_discrete
#print axioms CannasHarness.Chapter28OriginalGlobalMomentComponents.original_global_moment_component_iff_orbit
#print axioms CannasHarness.Chapter28OriginalGlobalMomentComponents.original_global_moment_component_isClopen
#print axioms CannasHarness.Chapter28OriginalGlobalMomentComponents.original_global_moment_single_orbit_of_preconnected_level
#print axioms CannasHarness.Chapter28RawBookGlobalFiniteMomentOrbits.original_global_orbit_moment_fiber_discrete
#print axioms CannasHarness.Chapter28RawBookGlobalFiniteMomentOrbits.original_global_orbit_moment_fiber_finite
#print axioms CannasHarness.Chapter28RawBookGlobalFiniteMomentOrbits.exists_original_uniform_global_moment_orbit_bound
#print axioms CannasHarness.Chapter28RawBookGlobalFiniteMomentOrbits.exists_original_global_moment_fiber_finite_orbit_representatives
#print axioms CannasHarness.Chapter28OriginalGlobalMomentComponents.OriginalMomentLevel
#print axioms CannasHarness.Chapter28OriginalGlobalMomentComponents.OriginalOrbitMomentLevel
#print axioms CannasHarness.Chapter28OriginalGlobalMomentComponents.originalMomentLevelProjection
