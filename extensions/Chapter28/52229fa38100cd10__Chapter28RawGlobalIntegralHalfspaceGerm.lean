import CannasHarness.Chapter28ActualGlobalLocalConeGerm
import CannasHarness.Chapter28NativeAmbientUnitCircleDirections

/-! A true local integral HALFSPACE germ of the GLOBAL original
moment image at every original point. The old nonlinear source chart
is upgraded using actual global orbit-moment injectivity and source
compactness. Selected normals retain genuine original-G injective
unit-period-circle/native-tangent certificates, not a supplied ambient
integral lattice extension. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28RawGlobalIntegralHalfspaceGerm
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

omit [T2Space G] [ConnectedSpace G] in
include ht in
theorem actual_original_GLOBAL_integral_halfspace_germ :
    ∃(n : ℕ)(Y : Fin n→D)(r : ℝ),0<r ∧
      (∀i,Nonempty (NativeUnitPeriodCircleDirection (G := G) (Y i))) ∧
      Set.range mu∩Metric.ball (mu p) r=
        {v : D→L[ℝ]ℝ | ∀i,(v-mu p) (Y i)≤0}∩Metric.ball (mu p) r := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup ID ∞
  obtain ⟨S0,C0,P0,J0,_⟩ := exists_raw_book_local_integral_moment_cone psi eta mu ht p
  let hPres := originalToric_pointPreservation psi eta mu ht
  let hMu : Continuous mu := ht.moment_map.smooth.continuous
  let hInv := originalToric_moment_invariant psi eta mu ht
  let W := actualLocalOrbitChartDomain eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0 hMu
  let C := actualIntegralMomentCone eta hPres S0 P0.uniform.factorization ht.effective ht.half_dimension
  let r := actualLocalOrbitChartRadius eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0
  let e := actualLocalConvexOrbitHomeomorph eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0 hMu hInv
  have hbase : pr p∈W := actualLocalOrbitChartDomain_base eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0 hMu hInv
  have hf : Continuous f := actualOriginalOrbitMoment_continuous psi mu hInv hMu
  have hFi : Function.Injective f := (actual_original_global_orbit_moment_injective_convex psi eta mu ht).1
  obtain ⟨delta,hd,hGerm⟩ := actual_global_image_local_cone_ball f hf hFi (pr p) W hbase C r
    (actualLocalOrbitChartRadius_pos eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0) e
    (actualLocalConvexOrbitHomeomorph_formula eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0 hMu hInv)
  let N := NativeHermitianModel (actualSliceHermitianData eta S0)
  let BR := actualNativePeriodRealBasis eta hPres S0 P0.uniform.factorization ht.effective ht.half_dimension
  refine ⟨Module.finrank ℂ N,fun i ↦ (BR i).val,delta,hd,?_,?_⟩
  · intro i
    exact actual_native_period_basis_ambient_unit_circle eta hPres S0 P0.uniform.factorization ht.effective ht.half_dimension i
  · change Set.range mu∩Metric.ball (mu p) delta=
      {v : D→L[ℝ]ℝ | v-mu p∈C}∩Metric.ball (mu p) delta
    rw [← originalOrbitMoment_range_eq_original psi eta mu ht]
    exact hGerm

end CannasHarness.Chapter28RawGlobalIntegralHalfspaceGerm
