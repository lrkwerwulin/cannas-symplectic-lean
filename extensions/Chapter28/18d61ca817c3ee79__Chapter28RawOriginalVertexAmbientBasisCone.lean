import CannasHarness.Chapter28RawOriginalPrimitiveIntegralNormals
import CannasHarness.Chapter28NativeAmbientBasisTransport
import CannasHarness.Chapter28ActualGlobalLocalConeGerm

/-! At each actual original extreme moment value the GLOBAL moment
image germ is a negative orthant in a Z-basis of ONE full ambient
original-G period lattice. No integral extension or vertex basis input. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology Module
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28RawOriginalVertexAmbientBasisCone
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


open CannasHarness.Chapter28RawOriginalToricFixedPoint
open CannasHarness.Chapter28OriginalAmbientExponential


open CannasHarness.Chapter28RawOriginalAmbientPeriodData
open CannasHarness.Chapter28NativeCircleAmbientPrimitive
open CannasHarness.Chapter28RawOriginalFiniteMomentHalfspaces
open CannasHarness.Chapter28ActualFiniteHalfspaceGlobalization
local notation "AD" => actualOriginalToricAmbientPeriodData psi eta mu ht
local notation "FP" => actualOriginalFiniteMomentHalfspaces psi eta mu ht


open CannasHarness.Chapter28NativeAmbientBasisTransport
open CannasHarness.Chapter28OriginalAmbientExponential
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualLocalConvexOrbitCoordinates
open CannasHarness.Chapter28ActualGlobalLocalConeGerm

omit [T2Space G] in
include ht in
theorem actual_original_extreme_moment_full_ambient_integral_cone
    (hExt : mu p∈(Set.range mu).extremePoints ℝ) :
    ∃n : ℕ,n=Module.finrank ℝ D ∧ ∃BZ : Basis (Fin n) ℤ (AD).lattice,
      ∃r : ℝ,0<r ∧ Set.range mu∩Metric.ball (mu p) r=
        {v : D→L[ℝ]ℝ | ∀i,(v-mu p) (BZ i).val≤0}∩Metric.ball (mu p) r := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ,D) ∞
  have hK := actual_original_extreme_moment_native_kernel_top psi eta mu ht p hExt
  obtain ⟨S0,C0,P0,J0,_⟩ := exists_raw_book_local_integral_moment_cone psi eta mu ht p
  let hPres := originalToric_pointPreservation psi eta mu ht
  let BD := actualOriginalAmbientPeriodData eta hPres S0 P0.uniform.factorization ht.effective ht.half_dimension hK
  let n := Module.finrank ℂ (NativeHermitianModel (actualSliceHermitianData eta S0))
  let BR0 := actualNativePeriodRealBasis eta hPres S0 P0.uniform.factorization ht.effective ht.half_dimension
  let BZ : Basis (Fin n) ℤ (AD).lattice := actualAmbientTransportedIntegralBasis (AD) BD
  have hn : n=Module.finrank ℝ D := by
    change BD.dimension=Module.finrank ℝ D
    simpa only [Fintype.card_fin] using (Module.finrank_eq_card_basis BD.realBasis).symm
  have hBZ (i : Fin n) : (BZ i).val=(BR0 i).val := by
    change (actualAmbientTransportedIntegralBasis (AD) BD i).val=(BR0 i).val
    rw [actualAmbientTransportedIntegralBasis_value]
    change (BR0.map (nativeTopSubmoduleEquiv (nativeOrbitKernel (ψ := psi) (p := p)) hK).toLinearEquiv) i=(BR0 i).val
    rw [Basis.map_apply]
    rfl
  let hMu : Continuous mu := ht.moment_map.smooth.continuous
  let hInv := originalToric_moment_invariant psi eta mu ht
  let W := actualLocalOrbitChartDomain eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0 hMu
  let Cone := actualIntegralMomentCone eta hPres S0 P0.uniform.factorization ht.effective ht.half_dimension
  let r0 := actualLocalOrbitChartRadius eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0
  let e := actualLocalConvexOrbitHomeomorph eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0 hMu hInv
  have hbase : pr p∈W := actualLocalOrbitChartDomain_base eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0 hMu hInv
  have hf : Continuous f := actualOriginalOrbitMoment_continuous psi mu hInv hMu
  have hFi : Function.Injective f := (actual_original_global_orbit_moment_injective_convex psi eta mu ht).1
  obtain ⟨r,hr,hGerm⟩ := actual_global_image_local_cone_ball f hf hFi (pr p) W hbase Cone r0
    (actualLocalOrbitChartRadius_pos eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0) e
    (actualLocalConvexOrbitHomeomorph_formula eta hPres S0 C0 P0 mu ht.effective ht.half_dimension J0 hMu hInv)
  have hOrig : Set.range mu∩Metric.ball (mu p) r=
      {v : D→L[ℝ]ℝ | v-mu p∈Cone}∩Metric.ball (mu p) r := by
    rw [← originalOrbitMoment_range_eq_original psi eta mu ht]
    exact hGerm
  refine ⟨n,hn,BZ,r,hr,hOrig.trans ?_⟩
  apply congrArg (fun Q : Set (D→L[ℝ]ℝ) ↦ Q∩Metric.ball (mu p) r)
  ext v
  change (∀i : Fin n,(v-mu p) (BR0 i).val≤0) ↔ ∀i : Fin n,(v-mu p) (BZ i).val≤0
  simp only [hBZ]

omit [T2Space G] in
include ht in
theorem actual_original_each_extreme_value_ambient_basis_cone
    (x : D→L[ℝ]ℝ) (hx : x∈(Set.range mu).extremePoints ℝ) :
    ∃n : ℕ,n=Module.finrank ℝ D ∧ ∃BZ : Basis (Fin n) ℤ (AD).lattice,
      ∃r : ℝ,0<r ∧ Set.range mu∩Metric.ball x r=
        {v : D→L[ℝ]ℝ | ∀i,(v-x) (BZ i).val≤0}∩Metric.ball x r := by
  obtain ⟨p,hp⟩ := hx.1
  have hpExt : mu p∈(Set.range mu).extremePoints ℝ := hp.symm ▸ hx
  simpa only [hp] using actual_original_extreme_moment_full_ambient_integral_cone psi eta mu ht p hpExt

end CannasHarness.Chapter28RawOriginalVertexAmbientBasisCone
