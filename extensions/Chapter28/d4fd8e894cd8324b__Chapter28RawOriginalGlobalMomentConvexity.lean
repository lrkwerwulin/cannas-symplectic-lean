import CannasHarness.Chapter28OriginalCompactConvexPatches
import CannasHarness.Chapter28CompactConvexPatchGlobalization
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! RAW original compact connected effective toric Hamiltonian data:
actual global orbit-moment injectivity, actual convex moment image,
and connected original moment fibers. Finite compact patch routes,
their real minimum, lifted corner variations and Euclidean direction
propagation are CONSTRUCTED, not supplied. The original dual norm is
not assumed strictly convex: a true finite-dimensional Euclidean
continuous linear equivalence is constructed and then removed. No
polytope, ambient lattice extension or full Delzant28.2 is claimed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28RawOriginalGlobalMomentConvexity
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

def nativeMomentEuclideanEquiv : (D→L[ℝ]ℝ) ≃L[ℝ]
    EuclideanSpace ℝ (Fin (Module.finrank ℝ (D→L[ℝ]ℝ))) :=
  (Module.finBasis ℝ (D→L[ℝ]ℝ)).equivFun.toContinuousLinearEquiv |>.trans
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ (D→L[ℝ]ℝ))) ℝ).symm

omit [T2Space G] [ConnectedSpace G] in
include ht in
/-- Actual full GLOBAL convexity and injectivity of the original
moment on the actual original G orbit quotient. No global connected
fiber, image cone, shortest path or chart witness is a premise. -/
theorem actual_original_global_orbit_moment_injective_convex :
    Function.Injective f ∧ Convex ℝ (Set.range mu) := by
  classical
  obtain ⟨s,K,hK,hCover,_hImage⟩ := exists_original_finite_compact_convex_moment_patch_cover psi eta mu ht
  let e := nativeMomentEuclideanEquiv (D := D)
  let F : B→EuclideanSpace ℝ (Fin (Module.finrank ℝ (D→L[ℝ]ℝ))) := fun q ↦ e (f q)
  let KK : s→Set B := fun i ↦ K i.val
  have hKK (i : s) : IsCompact (KK i) := (hK i.val).1
  have hFI (i : s) : Set.InjOn F (KK i) := by
    intro q hq r hr he
    exact (hK i.val).2.2.2 hq hr (e.injective he)
  have hFC (i : s) : Convex ℝ (F '' KK i) := by
    rintro _ ⟨q,hq,rfl⟩ _ ⟨r,hr,rfl⟩ a b ha hb hab
    obtain ⟨z,hz,hzm⟩ := (hK i.val).2.2.1 ⟨q,hq,rfl⟩ ⟨r,hr,rfl⟩ ha hb hab
    refine ⟨z,hz,?_⟩
    change e (f z)=a•e (f q)+b•e (f r)
    rw [hzm,e.map_add,e.map_smul,e.map_smul]
  have hCov (q : B) : ∃i : s,q∈interior (KK i) := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hCover (mem_univ q))
    obtain ⟨his,hq⟩ := mem_iUnion.mp hi
    exact ⟨⟨i,his⟩,hq⟩
  have hFcont : Continuous F := e.continuous.comp
    (actualOriginalOrbitMoment_continuous psi mu (originalToric_moment_invariant psi eta mu ht)
      ht.moment_map.smooth.continuous)
  obtain ⟨hFi,hFc⟩ := actual_global_injective_convex KK hKK F hFcont hFI hFC hCov
  have hfinj : Function.Injective f := by
    intro q r heq
    exact hFi (congrArg e heq)
  have hc0 : Convex ℝ (Set.range f) := by
    rintro _ ⟨q,rfl⟩ _ ⟨r,rfl⟩ a b ha hb hab
    obtain ⟨z,hz⟩ := hFc ⟨q,rfl⟩ ⟨r,rfl⟩ ha hb hab
    refine ⟨z,e.injective ?_⟩
    change e (f z)=e (a•f q+b•f r)
    rw [e.map_add,e.map_smul,e.map_smul]
    exact hz
  refine ⟨hfinj,?_⟩
  rw [← originalOrbitMoment_range_eq_original psi eta mu ht]
  exact hc0

omit [T2Space G] [ConnectedSpace G] in
include ht in
theorem actual_original_global_moment_fiber_iff_G_orbit (x y : M) :
    mu x=mu y ↔ ∃g : G,psi.action g x=y := by
  constructor
  · intro he
    have hinj := (actual_original_global_orbit_moment_injective_convex psi eta mu ht).1
    have hq : f (pr x)=f (pr y) := he
    exact (actualOriginalOrbitProjection_eq_iff psi x y).mp (hinj hq)
  · rintro ⟨g,hg⟩
    rw [← hg,originalToric_moment_invariant psi eta mu ht]

omit [T2Space G] in
include ht in
/-- Every actual GLOBAL original moment fiber is preconnected,
including the empty-fiber case. G connectedness is actually used. -/
theorem actual_original_global_moment_fiber_preconnected (lambda : D→L[ℝ]ℝ) :
    IsPreconnected (mu ⁻¹' {lambda}) := by
  by_cases hne : (mu ⁻¹' {lambda}).Nonempty
  · obtain ⟨x,hx⟩ := hne
    have hSet : mu ⁻¹' {lambda}=Set.range (fun g : G ↦ psi.action g x) := by
      ext y
      constructor
      · intro hy
        exact (actual_original_global_moment_fiber_iff_G_orbit psi eta mu ht x y).mp (hx.trans hy.symm)
      · rintro ⟨g,rfl⟩
        exact (originalToric_moment_invariant psi eta mu ht g x).trans hx
    rw [hSet]
    exact (isConnected_range (psi.smooth.continuous.comp (continuous_id.prodMk continuous_const))).isPreconnected
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isPreconnected_empty

omit [T2Space G] in
include ht in
theorem actual_original_global_moment_fiber_connected (lambda : D→L[ℝ]ℝ) (h : lambda∈Set.range mu) :
    IsConnected (mu ⁻¹' {lambda}) :=
  ⟨by obtain ⟨x,hx⟩ := h;exact ⟨x,hx⟩,
    actual_original_global_moment_fiber_preconnected psi eta mu ht lambda⟩

/-- Genuine HOMEOMORPHISM for the unchanged native original orbit
quotient and actual global original moment image. -/
def actualOriginalGlobalMomentHomeomorph : B ≃ₜ Set.range mu := by
  let ff : B→Set.range mu := fun q ↦ ⟨f q,by
    obtain ⟨x,rfl⟩ := actualOriginalOrbitProjection_surjective psi q
    exact ⟨x,rfl⟩⟩
  have hbij : Function.Bijective ff := by
    constructor
    · intro q r he
      exact (actual_original_global_orbit_moment_injective_convex psi eta mu ht).1 (congrArg Subtype.val he)
    · rintro ⟨v,x,rfl⟩
      exact ⟨pr x,rfl⟩
  let ee := Equiv.ofBijective ff hbij
  have hc : Continuous ee :=
    (actualOriginalOrbitMoment_continuous psi mu (originalToric_moment_invariant psi eta mu ht)
      ht.moment_map.smooth.continuous).subtype_mk _
  exact hc.homeoOfEquivCompactToT2

omit [T2Space G] [ConnectedSpace G] in
theorem actualOriginalGlobalMomentHomeomorph_formula (q : B) :
    (actualOriginalGlobalMomentHomeomorph psi eta mu ht q).val=f q := rfl

end CannasHarness.Chapter28RawOriginalGlobalMomentConvexity
