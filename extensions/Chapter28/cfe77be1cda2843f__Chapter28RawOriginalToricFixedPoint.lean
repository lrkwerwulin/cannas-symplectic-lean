import CannasHarness.Chapter28ExtremeLocalConeKernel
import CannasHarness.Chapter28NativeKernelTopFixedPoint

/-! Actual original toric fixed point constructed from a compact extreme
moment value. Neither fixed point nor full ambient lattice is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28RawOriginalToricFixedPoint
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


open CannasHarness.Chapter28ExtremeLocalConeKernel
open CannasHarness.Chapter28NativeKernelTopFixedPoint
open CannasHarness.Chapter28ActualOrbitReadoutKernel

omit [T2Space G] [ConnectedSpace G] in
include ht in
theorem actual_original_extreme_moment_native_kernel_top
    (hx : mu p∈(Set.range mu).extremePoints ℝ) : nativeOrbitKernel (ψ := psi) (p := p)=⊤ := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup ID ∞
  obtain ⟨S0,C0,P0,J0,_⟩ := exists_raw_book_local_integral_moment_cone psi eta mu ht p
  let hPres := originalToric_pointPreservation psi eta mu ht
  let U := actualLocalConeTargetWindow eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0
  have h0 : (0 : D→L[ℝ]ℝ)∈U := actualLocalConeTargetWindow_zero eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp (U).isOpen 0 h0
  apply actual_extreme_local_annihilator_kernel_top (Set.range mu) (mu p) hx
    (nativeOrbitKernel (ψ := psi) (p := p)) r hr
  intro l hl hnorm
  have hU : l∈U := hball (by simpa only [Metric.mem_ball,dist_zero_right] using hnorm)
  have hCone : l∈actualIntegralMomentCone eta hPres S0 P0.uniform.factorization ht.effective ht.half_dimension := by
    intro i
    rw [hl _ (actualNativePeriodRealBasis eta hPres S0 P0.uniform.factorization ht.effective ht.half_dimension i).property]
  obtain ⟨x,_hx,hmu⟩ := actualSmallCone_original_realization eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0 l hU hCone
  exact ⟨x,hmu⟩

omit [T2Space G] in
include ht in
theorem actual_original_extreme_moment_fixed_point
    (hx : mu p∈(Set.range mu).extremePoints ℝ) : ∀g : G,psi.action g p=p :=
  actual_fixed_point_of_native_kernel_top
    (actual_original_extreme_moment_native_kernel_top psi eta mu ht p hx)

omit [T2Space G] in
include ht in
theorem exists_actual_original_toric_fixed_point :
    ∃p : M,mu p∈(Set.range mu).extremePoints ℝ ∧
      nativeOrbitKernel (ψ := psi) (p := p)=⊤ ∧ ∀g : G,psi.action g p=p := by
  have hc : IsCompact (Set.range mu) := isCompact_range ht.moment_map.smooth.continuous
  obtain ⟨x,hx⟩ := hc.extremePoints_nonempty (Set.range_nonempty mu)
  obtain ⟨p,hp⟩ := hx.1
  refine ⟨p,hp ▸ hx,?_,?_⟩
  · exact actual_original_extreme_moment_native_kernel_top psi eta mu ht p (hp ▸ hx)
  · exact actual_original_extreme_moment_fixed_point psi eta mu ht p (hp ▸ hx)

end CannasHarness.Chapter28RawOriginalToricFixedPoint
