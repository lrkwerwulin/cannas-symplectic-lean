import CannasHarness.Chapter28OriginalFiniteConvexImageCover
import CannasHarness.Chapter28CompactConvexChartShrink

/-! Actual COMPACT convex moment patches around every native
original orbit, whose interiors cover. Finite compactness extracts a
finite cover; every patch is moment-injective. This supplies closed
finite-dimensional patches, not an assumed shortest-path theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28OriginalCompactConvexPatches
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
omit [T2Space G] [ConnectedSpace G] in
include ht in
theorem exists_original_compact_convex_moment_patch (q : B) :
    ∃K : Set B,IsCompact K ∧ q∈interior K ∧ Convex ℝ (f '' K) ∧ Set.InjOn f K := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup ID ∞
  obtain ⟨p0,hp0⟩ := actualOriginalOrbitProjection_surjective psi q
  obtain ⟨S0,C0,P0,J0,_⟩ := exists_raw_book_local_integral_moment_cone psi eta mu ht p0
  let hPres := originalToric_pointPreservation psi eta mu ht
  let hMu : Continuous mu := ht.moment_map.smooth.continuous
  let hInv := originalToric_moment_invariant psi eta mu ht
  let W := actualLocalOrbitChartDomain eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0 hMu
  let C := actualIntegralMomentCone eta hPres S0 P0.uniform.factorization ht.effective ht.half_dimension
  let r := actualLocalOrbitChartRadius eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0
  let e := actualLocalConvexOrbitHomeomorph eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0 hMu hInv
  have hbase : pr p0∈W := actualLocalOrbitChartDomain_base eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0 hMu hInv
  obtain ⟨K,hK,hpK,hConvK,hInjK⟩ := exists_compact_convex_chart_shrink f
    (actualOriginalOrbitMoment_continuous psi mu hInv hMu) (pr p0) W hbase C
    (actualIntegralMomentCone_closed eta hPres S0 P0.uniform.factorization ht.effective ht.half_dimension)
    (actualIntegralMomentCone_convex eta hPres S0 P0.uniform.factorization ht.effective ht.half_dimension)
    r (actualLocalOrbitChartRadius_pos eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0) e
    (actualLocalConvexOrbitHomeomorph_formula eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0 hMu hInv)
  exact ⟨K,hK,hp0 ▸ hpK,hConvK,hInjK⟩

omit [T2Space G] [ConnectedSpace G] in
include ht in
/-- FINITE COMPACT actual moment-injective convex-image patches have
interiors covering the whole original orbit quotient; their images
cover exactly the actual GLOBAL original moment image. -/
theorem exists_original_finite_compact_convex_moment_patch_cover :
    ∃(s : Finset B) (K : B→Set B),
      (∀q : B,IsCompact (K q) ∧ q∈interior (K q) ∧ Convex ℝ (f '' K q) ∧ Set.InjOn f (K q)) ∧
      Set.univ⊆⋃q∈s,interior (K q) ∧
      Set.range mu=⋃q∈s,f '' K q := by
  classical
  choose K hK hmem hConv hInj using exists_original_compact_convex_moment_patch psi eta mu ht
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun q ↦ interior (K q)) (fun _ ↦ isOpen_interior)
    (by intro q _;exact mem_iUnion.mpr ⟨q,hmem q⟩)
  refine ⟨s,K,fun q ↦ ⟨hK q,hmem q,hConv q,hInj q⟩,hs,?_⟩
  rw [← originalOrbitMoment_range_eq_original psi eta mu ht]
  ext v
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hs (mem_univ q))
    obtain ⟨his,hiq⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨his,⟨q,interior_subset hiq,rfl⟩⟩⟩
  · intro hv
    obtain ⟨i,hi⟩ := mem_iUnion.mp hv
    obtain ⟨_his,z,hz,hv⟩ := mem_iUnion.mp hi
    exact ⟨z,hv⟩

end CannasHarness.Chapter28OriginalCompactConvexPatches
