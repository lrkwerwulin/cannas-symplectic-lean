import CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates
import CannasHarness.Chapter28RawBookLocalIntegralMomentCone

/-! RAW original compact connected effective Hamiltonian toric manifold.
Every actual original orbit has a true invariant open neighborhood in
which moment equality is exactly original-G orbit equality, and an open
neighborhood in the unchanged global orbit quotient is homeomorphic,
by the literal normalized moment, to a convex cone-ball neighborhood.
No fiber-connectedness, cone chart or local inverse is supplied. These
are local results, NOT global injectivity/convexity or Delzant28.2. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28RawBookLocalMomentOrbitCoordinates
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

omit [T2Space G] [ConnectedSpace G] in
include ht in
/-- Local single-orbit fibers at EVERY original point, including
singular orbits. V is an actual invariant open neighborhood of the
whole orbit, not assumed to be a global moment-preimage. -/
theorem exists_raw_book_original_local_single_orbit_fibers :
    ∃V : TopologicalSpace.Opens M,
      Set.range (fun g : G ↦ psi.action g p)⊆(V : Set M) ∧
      (∀g : G,∀x : M,x∈V→psi.action g x∈V) ∧
      (∀x y : M,x∈V→y∈V→(mu x=mu y ↔ ∃g : G,psi.action g x=y)) := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup ID ∞
  obtain ⟨S0,C0,P0,J0,_⟩ := exists_raw_book_local_integral_moment_cone psi eta mu ht p
  let hPres := originalToric_pointPreservation psi eta mu ht
  exact ⟨⟨actualMomentMatchingOriginalImage eta hPres S0 C0 P0 J0.comparison.data J0.comparison.flow,
      J0.original_image_open⟩,J0.contains_original_orbit,J0.original_image_invariant,
    fun x y hx hy ↦ actualOriginalLocalMoment_fiber_iff_G_orbit
      eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0 x y hx hy⟩

omit [T2Space G] [ConnectedSpace G] in
include ht in
/-- A genuine locally convex moment chart on the native original orbit
quotient. The target A is constructed as the already-proved finite
integral halfspace cone intersected with a positive-radius ball. Its
continuous inverse is the actual original-M section followed by pr. -/
theorem exists_raw_book_original_convex_orbit_chart :
    ∃(A : Set (D→L[ℝ]ℝ)) (W : TopologicalSpace.Opens B),
      Convex ℝ A ∧ (0 : D→L[ℝ]ℝ)∈A ∧ pr p∈W ∧
      ∃e : W ≃ₜ A,∀q : W,(e q).val=f q.val-mu p := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup ID ∞
  obtain ⟨S0,C0,P0,J0,_⟩ := exists_raw_book_local_integral_moment_cone psi eta mu ht p
  let hPres := originalToric_pointPreservation psi eta mu ht
  let hMu : Continuous mu := ht.moment_map.smooth.continuous
  let hInv := originalToric_moment_invariant psi eta mu ht
  let A : Set (D→L[ℝ]ℝ) := {lambda | lambda∈actualIntegralMomentCone eta hPres S0
    P0.uniform.factorization ht.effective ht.half_dimension ∧
    lambda∈Metric.ball 0 (actualLocalOrbitChartRadius eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0)}
  let W := actualLocalOrbitChartDomain eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0 hMu
  refine ⟨A,W,actualConvexMomentTarget_convex eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0,?_,
    actualLocalOrbitChartDomain_base eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0 hMu hInv,?_,?_⟩
  · refine ⟨?_,Metric.mem_ball_self (actualLocalOrbitChartRadius_pos eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0)⟩
    intro i
    simp only [zero_apply,le_refl]
  · exact actualLocalConvexOrbitHomeomorph eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0 hMu hInv
  · exact actualLocalConvexOrbitHomeomorph_formula eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0 hMu hInv

omit [T2Space G] [ConnectedSpace G] in
include ht in
/-- Actual original descended moment is locally injective; no global
moment-fiber connectedness or injectivity is assumed or concluded. -/
theorem raw_book_original_orbit_moment_locally_injective (q : B) :
    ∃W : Set B,IsOpen W ∧ q∈W ∧ Set.InjOn f W := by
  obtain ⟨p0,hp0⟩ := actualOriginalOrbitProjection_surjective psi q
  obtain ⟨A,W,_hA,_h0,hp,e,he⟩ := exists_raw_book_original_convex_orbit_chart psi eta mu ht p0
  refine ⟨W,W.isOpen,hp0 ▸ hp,?_⟩
  intro x hx y hy hm
  have hcoord : e ⟨x,hx⟩=e ⟨y,hy⟩ := Subtype.ext (by rw [he,he,hm])
  exact congrArg Subtype.val (e.injective hcoord)

end CannasHarness.Chapter28RawBookLocalMomentOrbitCoordinates
