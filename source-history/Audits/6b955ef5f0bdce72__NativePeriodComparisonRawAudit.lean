import CannasHarness.Chapter28RawOriginalVertexAmbientBasisCone
import Mathlib.Algebra.Group.Int.Units
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology Module
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.NativePeriodComparisonRawAudit.Book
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


open CannasHarness.Chapter28RawOriginalPrimitiveIntegralNormals
open CannasHarness.Chapter28RawOriginalVertexAmbientBasisCone
local notation "IP" => actualOriginalPrimitiveIntegralHalfspaces psi eta mu ht
example : ∃A : NativeAmbientPeriodData D G,
    Nonempty (FiniteHalfspacePresentation (Set.range mu) (NativeAmbientPrimitivePeriod A)) :=
  exists_actual_original_primitive_integral_halfspaces psi eta mu ht
example (i : Fin (FP).count) : NativeAmbientPrimitivePeriod (AD) ((FP).normal i) :=
  actual_original_halfspace_normal_integral_primitive psi eta mu ht i
example (i : Fin (FP).count) : (FP).normal i∈(AD).lattice :=
  actual_original_halfspace_normal_in_full_ambient_period_kernel psi eta mu ht i
example (i : Fin (FP).count) (m : ℤ) (v : D) (hv : v∈(AD).lattice) (hb : (FP).normal i=m•v) : IsUnit m :=
  actual_original_halfspace_normal_no_nonunit_integer_factor psi eta mu ht i m v hv hb
example (i : Fin (FP).count) (t : ℝ) : (AD).exponential (t•(FP).normal i)=1 ↔ ∃m : ℤ,t=(m : ℝ) :=
  actual_original_halfspace_normal_ambient_return_times psi eta mu ht i t
example : Set.range mu={v : D→L[ℝ]ℝ | ∀i,v ((IP).normal i) ≤ (IP).bound i} :=
  actualOriginalPrimitiveIntegralHalfspaces_carrier psi eta mu ht
example (i : Fin (IP).count) : NativeAmbientPrimitivePeriod (AD) ((IP).normal i) := (IP).normal_good i
example : (IP).count=(FP).count := rfl
example (i : Fin (FP).count) : (IP).normal i=(FP).normal i := rfl
example (i : Fin (FP).count) : (IP).bound i=(FP).bound i := rfl
example (x : M) (i : Fin (IP).count) : mu x ((IP).normal i) ≤ (IP).bound i := by
  have hx : mu x∈Set.range mu := ⟨x,rfl⟩
  rw [actualOriginalPrimitiveIntegralHalfspaces_carrier psi eta mu ht] at hx
  exact hx i
example (i : Fin (FP).count) : ¬∃v : D,v∈(AD).lattice ∧ (FP).normal i=(2 : ℤ)•v := by
  rintro ⟨v,hv,hb⟩
  have hu := actual_original_halfspace_normal_no_nonunit_integer_factor psi eta mu ht i 2 v hv hb
  norm_num [Int.isUnit_iff] at hu
example (i : Fin (FP).count) : -((FP).normal i)∈(AD).lattice :=
  (AD).lattice.neg_mem (actual_original_halfspace_normal_in_full_ambient_period_kernel psi eta mu ht i)
example (hp : mu p∈(Set.range mu).extremePoints ℝ) :
    ∃n : ℕ,n=Module.finrank ℝ D ∧ ∃BZ : Basis (Fin n) ℤ (AD).lattice,
      ∃r : ℝ,0<r ∧ Set.range mu∩Metric.ball (mu p) r=
        {v : D→L[ℝ]ℝ | ∀i,(v-mu p) (BZ i).val≤0}∩Metric.ball (mu p) r :=
  actual_original_extreme_moment_full_ambient_integral_cone psi eta mu ht p hp
example (x : D→L[ℝ]ℝ) (hx : x∈(Set.range mu).extremePoints ℝ) :
    ∃n : ℕ,n=Module.finrank ℝ D ∧ ∃BZ : Basis (Fin n) ℤ (AD).lattice,
      ∃r : ℝ,0<r ∧ Set.range mu∩Metric.ball x r=
        {v : D→L[ℝ]ℝ | ∀i,(v-x) (BZ i).val≤0}∩Metric.ball x r :=
  actual_original_each_extreme_value_ambient_basis_cone psi eta mu ht x hx
example : ∃x : D→L[ℝ]ℝ,x∈(Set.range mu).extremePoints ℝ ∧
    ∃n : ℕ,n=Module.finrank ℝ D ∧ ∃BZ : Basis (Fin n) ℤ (AD).lattice,
      ∃r : ℝ,0<r ∧ Set.range mu∩Metric.ball x r=
        {v : D→L[ℝ]ℝ | ∀i,(v-x) (BZ i).val≤0}∩Metric.ball x r := by
  obtain ⟨p,hp,_hK,_hfixed⟩ := exists_actual_original_toric_fixed_point psi eta mu ht
  exact ⟨mu p,hp,actual_original_each_extreme_value_ambient_basis_cone psi eta mu ht (mu p) hp⟩
end CannasHarness.NativePeriodComparisonRawAudit.Book

namespace CannasHarness.NativePeriodComparisonRawAudit.Jets
open CannasHarness.Chapter28NativeOneParameterSameVelocity
variable {D G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "ID" => 𝓘(ℝ,D)
example (f g : ℝ→G) (hf0 : f 0=1) (hg0 : g 0=1)
    (hf : ContMDiff IR ID ∞ f) (hg : ContMDiff IR ID ∞ g) :
    actualNativeCurveInitialJet (D := D) (fun t ↦ f t*g t)=
      actualNativeCurveInitialJet (D := D) f+actualNativeCurveInitialJet (D := D) g :=
  actual_native_curve_mul_initial_jet f g hf0 hg0 hf hg
example (g : ℝ→G) (hg : ContMDiff IR ID ∞ g) :
    actualNativeCurveInitialJet (D := D) (fun t ↦ g (-t))= -actualNativeCurveInitialJet (D := D) g :=
  actual_native_curve_neg_time_initial_jet g hg
example (f g : ℝ→G) (hvel : mfderiv IR ID f 0 (1 : ℝ)=mfderiv IR ID g 0 (1 : ℝ)) :
    actualNativeCurveInitialJet (D := D) f=actualNativeCurveInitialJet (D := D) g :=
  actual_real_native_jet_eq_of_velocity_eq f g hvel
example (f g : ℝ→G) (hf0 : f 0=1) (hg0 : g 0=1)
    (hfadd : ∀t s,f (t+s)=f t*f s) (hgadd : ∀t s,g (t+s)=g t*g s)
    (hf : ContMDiff IR ID ∞ f) (hg : ContMDiff IR ID ∞ g)
    (hvel : mfderiv IR ID f 0 (1 : ℝ)=mfderiv IR ID g 0 (1 : ℝ)) : f=g :=
  actual_native_oneparameter_eq_of_same_velocity f g hf0 hg0 hfadd hgadd hf hg hvel
end CannasHarness.NativePeriodComparisonRawAudit.Jets

namespace CannasHarness.NativePeriodComparisonRawAudit.Ambient
open CannasHarness.Chapter28OriginalAmbientExponential
open CannasHarness.Chapter28AmbientNativeOneParameterComparison
open CannasHarness.Chapter28NativeAmbientBasisTransport
variable {D G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "ID" => 𝓘(ℝ,D)
variable (A B : NativeAmbientPeriodData D G)
example (b : D) : actualAmbientOneParameter A b 0=1 := actualAmbientOneParameter_zero A b
example (b : D) (t s : ℝ) : actualAmbientOneParameter A b (t+s)=actualAmbientOneParameter A b t*actualAmbientOneParameter A b s := actualAmbientOneParameter_add A b t s
example (b : D) : ContMDiff IR ID ∞ (actualAmbientOneParameter A b) := actualAmbientOneParameter_smooth A b
example (b : D) : mfderiv IR ID (actualAmbientOneParameter A b) 0 (1 : ℝ)=b := actualAmbientOneParameter_native_velocity A b
example (b : D) (f : ℝ→G) (h0 : f 0=1) (ha : ∀t s,f (t+s)=f t*f s)
    (hs : ContMDiff IR ID ∞ f) (hv : mfderiv IR ID f 0 (1 : ℝ)=b) : f=actualAmbientOneParameter A b :=
  actual_native_oneparameter_eq_ambient A b f h0 ha hs hv
example : A.exponential=B.exponential := actual_native_ambient_exponentials_agree A B
example : A.lattice=B.lattice := actual_native_ambient_period_lattices_agree A B
example (b : B.lattice) : (actualAmbientPeriodKernelEquiv A B b).val=b.val := actualAmbientPeriodKernelEquiv_value A B b
example (i : Fin B.dimension) : (actualAmbientTransportedIntegralBasis A B i).val=B.realBasis i := actualAmbientTransportedIntegralBasis_value A B i
end CannasHarness.NativePeriodComparisonRawAudit.Ambient

namespace CannasHarness.NativePeriodComparisonRawAudit.Circle
open CannasHarness.Chapter28OriginalAmbientExponential
open CannasHarness.Chapter28NativeAmbientUnitCircleDirections
open CannasHarness.Chapter28AmbientNativeOneParameterComparison
open CannasHarness.Chapter28NativeCircleAmbientPrimitive
variable {D G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
variable (A : NativeAmbientPeriodData D G) (b : D) (c : NativeUnitPeriodCircleDirection (G := G) b)
example : (fun t : ℝ ↦ c.circle (Circle.exp (2*Real.pi*t)))=actualAmbientOneParameter A b := actual_native_circle_curve_eq_ambient A b c
example (t : ℝ) : A.exponential (t•b)=1 ↔ ∃m : ℤ,t=(m : ℝ) := actual_native_circle_ambient_time_kernel A b c t
example : b∈A.lattice := actual_native_circle_mem_ambient_lattice A b c
example : NativeAmbientPrimitivePeriod A b := actual_native_circle_primitive_in_ambient A b c
example (m : ℤ) (v : D) (hv : v∈A.lattice) (hb : b=m•v) : IsUnit m := (actual_native_circle_primitive_in_ambient A b c).2.2 m v hv hb
example : ¬∃v : D,v∈A.lattice ∧ b=(2 : ℤ)•v := by
  rintro ⟨v,hv,hb⟩
  have hu := (actual_native_circle_primitive_in_ambient A b c).2.2 2 v hv hb
  norm_num [Int.isUnit_iff] at hu
end CannasHarness.NativePeriodComparisonRawAudit.Circle

-- ALL_NEW_AXIOM_AUDITS: all explicit new proofs/objects, constructors and data projections.
#print axioms CannasHarness.Chapter28AmbientNativeOneParameterComparison.actualAmbientOneParameter_zero
#print axioms CannasHarness.Chapter28AmbientNativeOneParameterComparison.actualAmbientOneParameter_add
#print axioms CannasHarness.Chapter28AmbientNativeOneParameterComparison.actualAmbientOneParameter_smooth
#print axioms CannasHarness.Chapter28AmbientNativeOneParameterComparison.actualAmbientOneParameter_native_velocity
#print axioms CannasHarness.Chapter28AmbientNativeOneParameterComparison.actual_native_oneparameter_eq_ambient
#print axioms CannasHarness.Chapter28AmbientNativeOneParameterComparison.actual_native_ambient_exponentials_agree
#print axioms CannasHarness.Chapter28AmbientNativeOneParameterComparison.actual_native_ambient_period_lattices_agree
#print axioms CannasHarness.Chapter28NativeAmbientBasisTransport.actualAmbientPeriodKernelEquiv_value
#print axioms CannasHarness.Chapter28NativeAmbientBasisTransport.actualAmbientTransportedIntegralBasis_value
#print axioms CannasHarness.Chapter28NativeCircleAmbientPrimitive.actual_native_circle_curve_eq_ambient
#print axioms CannasHarness.Chapter28NativeCircleAmbientPrimitive.actual_native_circle_ambient_time_kernel
#print axioms CannasHarness.Chapter28NativeCircleAmbientPrimitive.actual_native_circle_mem_ambient_lattice
#print axioms CannasHarness.Chapter28NativeCircleAmbientPrimitive.actual_native_circle_primitive_in_ambient
#print axioms CannasHarness.Chapter28NativeOneParameterSameVelocity.actual_native_curve_mul_initial_jet
#print axioms CannasHarness.Chapter28NativeOneParameterSameVelocity.actual_native_curve_neg_time_initial_jet
#print axioms CannasHarness.Chapter28NativeOneParameterSameVelocity.actual_real_native_jet_eq_of_velocity_eq
#print axioms CannasHarness.Chapter28NativeOneParameterSameVelocity.actual_native_oneparameter_eq_of_same_velocity
#print axioms CannasHarness.Chapter28RawOriginalPrimitiveIntegralNormals.actual_original_halfspace_normal_integral_primitive
#print axioms CannasHarness.Chapter28RawOriginalPrimitiveIntegralNormals.actual_original_halfspace_normal_in_full_ambient_period_kernel
#print axioms CannasHarness.Chapter28RawOriginalPrimitiveIntegralNormals.actual_original_halfspace_normal_no_nonunit_integer_factor
#print axioms CannasHarness.Chapter28RawOriginalPrimitiveIntegralNormals.actual_original_halfspace_normal_ambient_return_times
#print axioms CannasHarness.Chapter28RawOriginalPrimitiveIntegralNormals.actualOriginalPrimitiveIntegralHalfspaces_carrier
#print axioms CannasHarness.Chapter28RawOriginalPrimitiveIntegralNormals.exists_actual_original_primitive_integral_halfspaces
#print axioms CannasHarness.Chapter28RawOriginalVertexAmbientBasisCone.actual_original_extreme_moment_full_ambient_integral_cone
#print axioms CannasHarness.Chapter28RawOriginalVertexAmbientBasisCone.actual_original_each_extreme_value_ambient_basis_cone
#print axioms CannasHarness.Chapter28AmbientNativeOneParameterComparison.actualAmbientOneParameter
#print axioms CannasHarness.Chapter28NativeAmbientBasisTransport.actualAmbientPeriodKernelEquiv
#print axioms CannasHarness.Chapter28NativeAmbientBasisTransport.actualAmbientTransportedIntegralBasis
#print axioms CannasHarness.Chapter28NativeCircleAmbientPrimitive.NativeAmbientPrimitivePeriod
#print axioms CannasHarness.Chapter28NativeOneParameterSameVelocity.actualNativeCurveInitialJet
#print axioms CannasHarness.Chapter28RawOriginalPrimitiveIntegralNormals.actualOriginalPrimitiveIntegralHalfspaces
