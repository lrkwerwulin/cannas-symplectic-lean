import CannasHarness.Chapter28NativeCircleAmbientPrimitive
import CannasHarness.Chapter28RawOriginalFiniteMomentHalfspaces
/-! Original moment-image inequalities now have genuine primitive
integral normals in one SAME full ORIGINAL-G period lattice. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology Module
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28RawOriginalPrimitiveIntegralNormals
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

omit [T2Space G] in
include ht in
theorem actual_original_halfspace_normal_integral_primitive (i : Fin (FP).count) :
    NativeAmbientPrimitivePeriod (AD) ((FP).normal i) := by
  obtain ⟨c⟩ := actualOriginalFiniteMomentHalfspaces_native_circle psi eta mu ht i
  exact actual_native_circle_primitive_in_ambient (AD) ((FP).normal i) c

omit [T2Space G] in
include ht in
theorem actual_original_halfspace_normal_in_full_ambient_period_kernel (i : Fin (FP).count) :
    (FP).normal i∈(AD).lattice :=
  (actual_original_halfspace_normal_integral_primitive psi eta mu ht i).1

omit [T2Space G] in
include ht in
theorem actual_original_halfspace_normal_no_nonunit_integer_factor (i : Fin (FP).count)
    (m : ℤ) (v : D) (hv : v∈(AD).lattice) (hb : (FP).normal i=m•v) : IsUnit m :=
  (actual_original_halfspace_normal_integral_primitive psi eta mu ht i).2.2 m v hv hb

omit [T2Space G] in
include ht in
theorem actual_original_halfspace_normal_ambient_return_times (i : Fin (FP).count) (t : ℝ) :
    (AD).exponential (t•(FP).normal i)=1 ↔ ∃m : ℤ,t=(m : ℝ) := by
  obtain ⟨c⟩ := actualOriginalFiniteMomentHalfspaces_native_circle psi eta mu ht i
  exact actual_native_circle_ambient_time_kernel (AD) ((FP).normal i) c t

omit [T2Space G] in
include ht in
def actualOriginalPrimitiveIntegralHalfspaces :
    FiniteHalfspacePresentation (Set.range mu) (NativeAmbientPrimitivePeriod (AD)) where
  count := (FP).count
  normal := (FP).normal
  bound := (FP).bound
  normal_good := actual_original_halfspace_normal_integral_primitive psi eta mu ht
  carrier_eq := actualOriginalFiniteMomentHalfspaces_carrier psi eta mu ht

omit [T2Space G] in
include ht in
theorem actualOriginalPrimitiveIntegralHalfspaces_carrier :
    Set.range mu={v : D→L[ℝ]ℝ | ∀i,
      v ((actualOriginalPrimitiveIntegralHalfspaces psi eta mu ht).normal i)≤
        (actualOriginalPrimitiveIntegralHalfspaces psi eta mu ht).bound i} :=
  (actualOriginalPrimitiveIntegralHalfspaces psi eta mu ht).carrier_eq

omit [T2Space G] in
include ht in
theorem exists_actual_original_primitive_integral_halfspaces :
    ∃A : NativeAmbientPeriodData D G,
      Nonempty (FiniteHalfspacePresentation (Set.range mu) (NativeAmbientPrimitivePeriod A)) :=
  ⟨(AD),⟨actualOriginalPrimitiveIntegralHalfspaces psi eta mu ht⟩⟩

end CannasHarness.Chapter28RawOriginalPrimitiveIntegralNormals
