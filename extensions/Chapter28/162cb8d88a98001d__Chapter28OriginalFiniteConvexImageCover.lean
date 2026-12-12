import CannasHarness.Chapter28RawBookLocalMomentOrbitCoordinates

/-! A genuinely constructed FINITE cover of the actual compact orbit
quotient by original moment-injective open sets with CONVEX images.
The global moment image is exactly the finite union of these images.
Finite union of convex sets is NOT asserted globally convex. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28OriginalFiniteConvexImageCover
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
omit [T2Space G] [ConnectedSpace G] in
include ht in
theorem originalOrbitMoment_locally_convex_image (q : B) :
    ∃U : TopologicalSpace.Opens B,q∈U ∧ Convex ℝ (f '' (U : Set B)) ∧ Set.InjOn f U := by
  obtain ⟨p0,hp0⟩ := actualOriginalOrbitProjection_surjective psi q
  obtain ⟨A,W,hA,_h0,hW,e,he⟩ := exists_raw_book_original_convex_orbit_chart psi eta mu ht p0
  have hImage : f '' (W : Set B)=(fun v : D→L[ℝ]ℝ ↦ mu p0+v) '' A := by
    ext v
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨(e ⟨z,hz⟩).val,(e ⟨z,hz⟩).property,?_⟩
      rw [he]
      abel_nf
    · rintro ⟨v,hv,rfl⟩
      let z : W := e.symm ⟨v,hv⟩
      have hz : (e z).val=v := congrArg Subtype.val (e.apply_symm_apply ⟨v,hv⟩)
      have hz' : f z.val-mu p0=v := (he z).symm.trans hz
      refine ⟨z.val,z.property,?_⟩
      simpa only [add_comm] using (sub_eq_iff_eq_add.mp hz')
  refine ⟨W,hp0 ▸ hW,?_,?_⟩
  · rw [hImage]
    exact hA.translate (mu p0)
  · intro x hx y hy hm
    have hcoord : e ⟨x,hx⟩=e ⟨y,hy⟩ := Subtype.ext (by rw [he,he,hm])
    exact congrArg Subtype.val (e.injective hcoord)

omit [T2Space G] [ConnectedSpace G] in
omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] [CompactSpace G] [T2Space M] in
include ht in
theorem originalOrbitMoment_range_eq_original : Set.range f=Set.range mu := by
  ext v
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨x,rfl⟩ := actualOriginalOrbitProjection_surjective psi q
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨pr x,rfl⟩

omit [T2Space G] [ConnectedSpace G] in
include ht in
/-- Actual FINITE locally convex, moment-injective original-orbit
charts cover the whole quotient and their images cover EXACTLY the
GLOBAL moment image. This is a route toward, not proof of, convexity. -/
theorem exists_original_finite_convex_moment_image_cover :
    ∃(s : Finset B) (U : B→TopologicalSpace.Opens B),
      (∀q : B,q∈U q ∧ Convex ℝ (f '' (U q : Set B)) ∧ Set.InjOn f (U q)) ∧
      Set.univ⊆⋃q∈s,(U q : Set B) ∧
      Set.range mu=⋃q∈s,f '' (U q : Set B) := by
  classical
  choose U hU hConv hInj using originalOrbitMoment_locally_convex_image psi eta mu ht
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun q ↦ (U q : Set B)) (fun q ↦ (U q).isOpen)
    (by intro q _;exact mem_iUnion.mpr ⟨q,hU q⟩)
  refine ⟨s,U,fun q ↦ ⟨hU q,hConv q,hInj q⟩,hs,?_⟩
  rw [← originalOrbitMoment_range_eq_original psi eta mu ht]
  ext v
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hs (mem_univ q))
    obtain ⟨his,hiq⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨his,⟨q,hiq,rfl⟩⟩⟩
  · intro hv
    obtain ⟨i,hi⟩ := mem_iUnion.mp hv
    obtain ⟨_his,z,hz,hv⟩ := mem_iUnion.mp hi
    exact ⟨z,hv⟩

omit [T2Space G] [ConnectedSpace G] in
omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] [CompactSpace G] [T2Space M] in
include ht in
theorem actual_original_global_moment_image_compact_connected :
    IsCompact (Set.range mu) ∧ IsConnected (Set.range mu) :=
  ⟨isCompact_range ht.moment_map.smooth.continuous,isConnected_range ht.moment_map.smooth.continuous⟩

end CannasHarness.Chapter28OriginalFiniteConvexImageCover
