import CannasHarness.Chapter28RawOriginalAmbientPeriodData
import CannasHarness.Chapter28NativeOneParameterUniqueness
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology Module
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.AmbientPeriodRawAudit.Book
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
local notation "AD" => actualOriginalToricAmbientPeriodData psi eta mu ht
example : Nonempty (NativeAmbientPeriodData D G) := exists_raw_original_ambient_period_data psi eta mu ht
example : ∃p : M,mu p∈(Set.range mu).extremePoints ℝ ∧
    nativeOrbitKernel (ψ := psi) (p := p)=⊤ ∧ ∀g : G,psi.action g p=p :=
  exists_actual_original_toric_fixed_point psi eta mu ht
example (hx : mu p∈(Set.range mu).extremePoints ℝ) : ∀g : G,psi.action g p=p :=
  actual_original_extreme_moment_fixed_point psi eta mu ht p hx
example (hx : mu p∈(Set.range mu).extremePoints ℝ) : nativeOrbitKernel (ψ := psi) (p := p)=⊤ :=
  actual_original_extreme_moment_native_kernel_top psi eta mu ht p hx
example : (AD).dimension=Module.finrank ℝ D := actualOriginalToricAmbientPeriodData_dimension psi eta mu ht
example : (AD).exponential 0=1 := (AD).zero
example (a b : D) : (AD).exponential (a+b)=(AD).exponential a*(AD).exponential b := (AD).add a b
example : ContMDiff ID ID ∞ (AD).exponential := (AD).smooth
example : mfderiv ID ID (AD).exponential 0=ContinuousLinearMap.id ℝ D := (AD).native_jet
example (g : G) : ∃b : D,(AD).exponential b=g := (AD).onto g
example (b : D) : b∈(AD).lattice ↔ (AD).exponential b=1 := (AD).lattice_iff b
example (i : Fin (AD).dimension) : ((AD).integralBasis i).val=(AD).realBasis i := (AD).basis_values i
example : (0 : D)∈(AD).lattice := (AD).lattice.zero_mem
example (i : Fin (AD).dimension) : (AD).exponential ((AD).realBasis i)=1 := by
  apply ((AD).lattice_iff _).mp
  rw [← (AD).basis_values i]
  exact ((AD).integralBasis i).property
example : ∃(exp0 : D→G)(L : AddSubgroup D)(BR : Basis (Fin (Module.finrank ℝ D)) ℝ D)
    (BZ : Basis (Fin (Module.finrank ℝ D)) ℤ L),
    ContMDiff ID ID ∞ exp0 ∧ Function.Surjective exp0 ∧
    exp0 0=1 ∧ (∀a b,exp0 (a+b)=exp0 a*exp0 b) ∧
    mfderiv ID ID exp0 0=ContinuousLinearMap.id ℝ D ∧
    (∀b,b∈L ↔ exp0 b=1) ∧ ∀i,(BZ i).val=BR i :=
  actualOriginalToricAmbientPeriodData_true_period_basis psi eta mu ht
end CannasHarness.AmbientPeriodRawAudit.Book

namespace CannasHarness.AmbientPeriodRawAudit.GeneralExtreme
open CannasHarness.Chapter28ExtremeLocalConeKernel
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
example (P : Set V) (x : V) (hx : x∈P.extremePoints ℝ) (L : Submodule ℝ V)
    (r : ℝ) (hr : 0<r) (hLocal : ∀v∈L,‖v‖<r→x+v∈P) : L=⊥ :=
  actual_extreme_local_subspace_eq_bot P x hx L r hr hLocal
example {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    (P : Set (D→L[ℝ]ℝ)) (x : D→L[ℝ]ℝ) (hx : x∈P.extremePoints ℝ)
    (K : Submodule ℝ D) (r : ℝ) (hr : 0<r)
    (hLocal : ∀l : D→L[ℝ]ℝ,(∀b∈K,l b=0)→‖l‖<r→x+l∈P) : K=⊤ :=
  actual_extreme_local_annihilator_kernel_top P x hx K r hr hLocal
end CannasHarness.AmbientPeriodRawAudit.GeneralExtreme

namespace CannasHarness.AmbientPeriodRawAudit.NativeAction
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28NativeKernelTopFixedPoint
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {psi : SmoothAction D G E M} {p : M}
example (F : ActualOrbitLocalFactorization psi p) (hK : nativeOrbitKernel (ψ := psi) (p := p)=⊤) :
    Subsingleton F.parameter := actual_readout_parameter_subsingleton_of_native_kernel_top F hK
example (hK : nativeOrbitKernel (ψ := psi) (p := p)=⊤) : IsOpen (psi.stabilizer p : Set G) :=
  actual_stabilizer_open_of_native_kernel_top hK
example [PreconnectedSpace G] (hK : nativeOrbitKernel (ψ := psi) (p := p)=⊤) : ∀g : G,psi.action g p=p :=
  actual_fixed_point_of_native_kernel_top hK
end CannasHarness.AmbientPeriodRawAudit.NativeAction

namespace CannasHarness.AmbientPeriodRawAudit.OneParameter
open CannasHarness.Chapter28NativeOneParameterUniqueness
variable {D G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
example (h : ℝ→G) (h0 : h 0=1) (hadd : ∀t s,h (t+s)=h t*h s)
    (hs : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,D) ∞ h) (hj : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) h 0=0) : ∀t : ℝ,h t=1 :=
  actual_native_oneparameter_zero_jet_trivial h h0 hadd hs hj
example : ∀t : ℝ,(fun _ : ℝ ↦ (1 : G)) t=1 := by
  apply actual_native_oneparameter_zero_jet_trivial (D := D) (fun _ ↦ (1 : G)) rfl
    (by intro t s; exact (one_mul 1).symm) contMDiff_const
  exact mfderiv_const
end CannasHarness.AmbientPeriodRawAudit.OneParameter

namespace CannasHarness.AmbientPeriodRawAudit.NativeLinearComposition
open CannasHarness.Chapter28NativeLinearJetComposition
variable {V D G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
example (f : V→G) (hf : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,D) ∞ f) (L : D→L[ℝ]V) (A : V→L[ℝ]D)
    (hj : (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,D) f 0 : V→L[ℝ]D)=A) :
    (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (f ∘ L) 0 : D→L[ℝ]D)=A.comp L :=
  actual_native_comp_linear_jet f hf L A hj
example (A L : D→L[ℝ]D) :
    (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (A ∘ L) 0 : D→L[ℝ]D)=A.comp L := by
  apply actual_native_comp_linear_jet A A.contDiff.contMDiff L A
  rw [mfderiv_eq_fderiv,ContinuousLinearMap.fderiv]
end CannasHarness.AmbientPeriodRawAudit.NativeLinearComposition

-- ALL_NEW_AXIOM_AUDITS: all explicit new proofs/objects, constructors and data projections.
#print axioms CannasHarness.Chapter28ExtremeLocalConeKernel.actual_extreme_local_subspace_eq_bot
#print axioms CannasHarness.Chapter28ExtremeLocalConeKernel.actual_extreme_local_annihilator_kernel_top
#print axioms CannasHarness.Chapter28NativeKernelTopFixedPoint.actual_readout_parameter_subsingleton_of_native_kernel_top
#print axioms CannasHarness.Chapter28NativeKernelTopFixedPoint.actual_stabilizer_open_of_native_kernel_top
#print axioms CannasHarness.Chapter28NativeKernelTopFixedPoint.actual_fixed_point_of_native_kernel_top
#print axioms CannasHarness.Chapter28NativeLinearJetComposition.actual_native_comp_linear_jet
#print axioms CannasHarness.Chapter28NativeOneParameterUniqueness.actual_native_oneparameter_zero_jet_trivial
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.nativeTopSubmoduleEquiv_apply
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.actualOriginalAmbientExponential_zero
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.actualOriginalAmbientExponential_add
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.actualOriginalAmbientExponential_smooth
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.actualOriginalAmbientExponential_native_jet
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.actualOriginalAmbientExponential_surjective
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.actualOriginalAmbientPeriodLattice_iff
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.actualOriginalAmbientIntegralBasis_val
#print axioms CannasHarness.Chapter28RawOriginalAmbientPeriodData.exists_raw_original_ambient_period_data
#print axioms CannasHarness.Chapter28RawOriginalAmbientPeriodData.actualOriginalToricAmbientPeriodData_dimension
#print axioms CannasHarness.Chapter28RawOriginalAmbientPeriodData.actualOriginalToricAmbientPeriodData_true_period_basis
#print axioms CannasHarness.Chapter28RawOriginalToricFixedPoint.actual_original_extreme_moment_native_kernel_top
#print axioms CannasHarness.Chapter28RawOriginalToricFixedPoint.actual_original_extreme_moment_fixed_point
#print axioms CannasHarness.Chapter28RawOriginalToricFixedPoint.exists_actual_original_toric_fixed_point
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.NativeAmbientPeriodData
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.NativeAmbientPeriodData.mk
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.nativeTopSubmoduleEquiv
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.actualOriginalAmbientExponential
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.actualOriginalAmbientExponentialAddHom
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.actualOriginalAmbientPeriodLattice
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.actualOriginalAmbientPeriodEquiv
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.actualOriginalAmbientIntegralBasis
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.actualOriginalAmbientRealBasis
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.actualOriginalAmbientPeriodData
#print axioms CannasHarness.Chapter28RawOriginalAmbientPeriodData.actualOriginalToricAmbientPeriodData
#print axioms CannasHarness.Chapter28NativeOneParameterUniqueness.realParameterChart
#print axioms CannasHarness.Chapter28NativeOneParameterUniqueness.realParameterConnected
#print axioms CannasHarness.Chapter28NativeOneParameterUniqueness.realParameterLie
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.NativeAmbientPeriodData.dimension
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.NativeAmbientPeriodData.exponential
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.NativeAmbientPeriodData.zero
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.NativeAmbientPeriodData.add
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.NativeAmbientPeriodData.smooth
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.NativeAmbientPeriodData.native_jet
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.NativeAmbientPeriodData.onto
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.NativeAmbientPeriodData.lattice
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.NativeAmbientPeriodData.lattice_iff
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.NativeAmbientPeriodData.realBasis
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.NativeAmbientPeriodData.integralBasis
#print axioms CannasHarness.Chapter28OriginalAmbientExponential.NativeAmbientPeriodData.basis_values
