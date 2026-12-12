import CannasHarness.Chapter28RawBookLocalMomentOrbitCoordinates
import CannasHarness.Chapter28CompactLocallyInjectiveFibers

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
namespace CannasHarness.Chapter28RawBookGlobalFiniteMomentOrbits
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
omit [T2Space G] [ConnectedSpace G] in
include ht in
theorem original_global_orbit_moment_fiber_discrete (lambda : D→L[ℝ]ℝ) :
    IsDiscrete (f ⁻¹' {lambda}) :=
  actual_fiber_discrete f (raw_book_original_orbit_moment_locally_injective psi eta mu ht) lambda

omit [T2Space G] [ConnectedSpace G] in
include ht in
theorem original_global_orbit_moment_fiber_finite (lambda : D→L[ℝ]ℝ) :
    (f ⁻¹' {lambda}).Finite :=
  actual_fiber_finite f (raw_book_original_orbit_moment_locally_injective psi eta mu ht)
    (actualOriginalOrbitMoment_continuous psi mu (originalToric_moment_invariant psi eta mu ht)
      ht.moment_map.smooth.continuous) lambda

omit [T2Space G] [ConnectedSpace G] in
include ht in
/-- One GLOBAL finite bound on the number of G-orbits of every fiber.
It is not silently set equal to one. -/
theorem exists_original_uniform_global_moment_orbit_bound :
    ∃N : ℕ,∀lambda : D→L[ℝ]ℝ,(f ⁻¹' {lambda}).ncard≤N :=
  exists_uniform_fiber_card_bound f (raw_book_original_orbit_moment_locally_injective psi eta mu ht)

omit [T2Space G] [ConnectedSpace G] in
include ht in
/-- An actual finite set of points in the original manifold, whose
whole original-G orbits are EXACTLY the GLOBAL moment fiber. No
finite-fiber or connected-fiber witness is a premise. -/
theorem exists_original_global_moment_fiber_finite_orbit_representatives (lambda : D→L[ℝ]ℝ) :
    ∃s : Finset M,∀x : M,mu x=lambda ↔ ∃y∈s,∃g : G,psi.action g y=x := by
  classical
  let rep : B→M := fun q ↦ Classical.choose (actualOriginalOrbitProjection_surjective psi q)
  have hp (q : B) : pr (rep q)=q := Classical.choose_spec (actualOriginalOrbitProjection_surjective psi q)
  have hfin := original_global_orbit_moment_fiber_finite psi eta mu ht lambda
  let sf := hfin.toFinset
  refine ⟨sf.image rep,?_⟩
  intro x
  constructor
  · intro hx
    have hq : pr x∈sf := by
      change pr x∈(original_global_orbit_moment_fiber_finite psi eta mu ht lambda).toFinset
      exact hfin.mem_toFinset.mpr hx
    refine ⟨rep (pr x),Finset.mem_image.mpr ⟨pr x,hq,rfl⟩,?_⟩
    exact (actualOriginalOrbitProjection_eq_iff psi (rep (pr x)) x).mp (hp (pr x))
  · rintro ⟨y,hy,g,hg⟩
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    have hfq : f q=lambda := hfin.mem_toFinset.mp hq
    have hmu : mu (rep q)=lambda := by
      rw [← actualOriginalOrbitMoment_projection psi mu (originalToric_moment_invariant psi eta mu ht),hp]
      exact hfq
    rw [← hg,originalToric_moment_invariant psi eta mu ht]
    exact hmu

end CannasHarness.Chapter28RawBookGlobalFiniteMomentOrbits
