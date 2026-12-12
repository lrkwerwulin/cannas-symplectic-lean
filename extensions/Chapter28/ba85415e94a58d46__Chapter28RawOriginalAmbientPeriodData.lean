import CannasHarness.Chapter28OriginalAmbientExponential
/-! No fixed-point, Lie-product, period lattice or basis witness is
input: all are actually constructed from unchanged original toric data. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology Module
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28RawOriginalAmbientPeriodData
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

omit [T2Space G] in
include ht in
theorem exists_raw_original_ambient_period_data : Nonempty (NativeAmbientPeriodData D G) := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup ID ∞
  obtain ⟨p,_hext,hK,_hfixed⟩ := exists_actual_original_toric_fixed_point psi eta mu ht
  obtain ⟨S0,C0,P0,_J0,_⟩ := exists_raw_book_local_integral_moment_cone psi eta mu ht p
  exact ⟨actualOriginalAmbientPeriodData eta (originalToric_pointPreservation psi eta mu ht)
    S0 P0.uniform.factorization ht.effective ht.half_dimension hK⟩

omit [T2Space G] in
include ht in
def actualOriginalToricAmbientPeriodData : NativeAmbientPeriodData D G :=
  Classical.choice (exists_raw_original_ambient_period_data psi eta mu ht)

omit [T2Space G] in
include ht in
theorem actualOriginalToricAmbientPeriodData_dimension :
    (actualOriginalToricAmbientPeriodData psi eta mu ht).dimension=Module.finrank ℝ D := by
  let A := actualOriginalToricAmbientPeriodData psi eta mu ht
  have h := Module.finrank_eq_card_basis A.realBasis
  simpa only [Fintype.card_fin] using h.symm

omit [T2Space G] in
include ht in
theorem actualOriginalToricAmbientPeriodData_true_period_basis :
    ∃(exp0 : D→G)(L : AddSubgroup D)(BR : Basis (Fin (Module.finrank ℝ D)) ℝ D)
      (BZ : Basis (Fin (Module.finrank ℝ D)) ℤ L),
      ContMDiff ID ID ∞ exp0 ∧ Function.Surjective exp0 ∧
      exp0 0=1 ∧ (∀a b,exp0 (a+b)=exp0 a*exp0 b) ∧
      mfderiv ID ID exp0 0=ContinuousLinearMap.id ℝ D ∧
      (∀b,b∈L ↔ exp0 b=1) ∧ ∀i,(BZ i).val=BR i := by
  let A := actualOriginalToricAmbientPeriodData psi eta mu ht
  have hd : A.dimension=Module.finrank ℝ D := actualOriginalToricAmbientPeriodData_dimension psi eta mu ht
  let e : Fin A.dimension≃Fin (Module.finrank ℝ D) := finCongr hd
  refine ⟨A.exponential,A.lattice,A.realBasis.reindex e,A.integralBasis.reindex e,
    A.smooth,A.onto,A.zero,A.add,A.native_jet,A.lattice_iff,?_⟩
  intro i
  simpa only [Basis.reindex_apply] using A.basis_values (e.symm i)

end CannasHarness.Chapter28RawOriginalAmbientPeriodData
