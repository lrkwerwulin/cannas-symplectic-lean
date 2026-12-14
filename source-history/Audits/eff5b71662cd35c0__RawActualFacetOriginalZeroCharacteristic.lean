import CannasHarness.Chapter29ActualFacetOriginalZeroCharacteristic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped BigOperators ContDiff Manifold
namespace RawActualFacetOriginalZeroCharacteristic
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetNativeZeroJet
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetAllZeroRegularCharts
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualFacetKernelOriginalLieAtlas
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroSmoothInclusion
open CannasHarness.Chapter29ActualFacetZeroKernelPhaseNativeJet
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalQuotientVertical
open CannasHarness.Chapter29ActualFacetNativePeriodKernel
open CannasHarness.Chapter29ActualFacetBookCharacteristicLinear
open CannasHarness.Chapter29ActualFacetNativeOrbitFundamental
open CannasHarness.Chapter29ActualFacetOriginalZeroCharacteristic

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "E" => (↥A.indices → ℂ)
local notation "N" => facetNormalKernel A
local notation "H" => (facetPhaseNormal A).ker
local notation "Z" => facetLevel A
local notation "Ez" => facetZeroModel A
local notation "Q" => facetQuotient A
local notation "Mark" => FacetQuotientVertexMark A
local notation "Eh(" m ")" => CircleProductModel (facetPhysicalInactive A (m).vertex)
local notation "HA(" m ")" => facetKernelNativeChartedSpace A (m).vertex (m).dual
local notation "Ih(" m ")" => 𝓘(ℝ,Eh(m))
local notation "Ip" => 𝓘(ℝ,N)
local notation "Iz" => 𝓘(ℝ,Ez)
local notation "Ia" => 𝓘(ℝ,E)
local notation "Iq" => 𝓘(ℝ,K → ℂ)
local notation "Inc" => facetZeroAmbientInclusion A
local notation "C(" a "," t ")" => facetPeriodKernelLine A a t

local instance rawCharacteristicTargetNorm (B : ActualPrimitiveFacetPresentation K I P) :
    NormedAddCommGroup (facetRestrictedMomentTarget B) := inferInstance
local instance rawCharacteristicTargetReal (B : ActualPrimitiveFacetPresentation K I P) :
    NormedSpace ℝ (facetRestrictedMomentTarget B) := inferInstance

theorem raw_signed_original_monomial_phase (a : N) (t : ℝ) (k : K) :
    (∏ i : ↥A.indices, Circle.exp ((2 * Real.pi) * (t * a.val i)) ^ (A.rows i.val k)) =
      (1 : Circle) := by
  have h : facetPhaseNormal A (C(a,t)).val = 1 := (C(a,t)).property
  exact congrFun h k

theorem raw_actual_ambient_velocity (x : Z) (a : N) :
    HasDerivAt (fun t : ℝ ↦ fun i : ↥A.indices ↦
      (Circle.exp ((2 * Real.pi) * (t * a.val i)) : ℂ) * x.val i)
      (fun i ↦ ((2 * Real.pi * a.val i : ℝ) : ℂ) * Complex.I * x.val i) 0 := by
  have h := facetOriginalPeriodLineOrbit_ambient_hasDerivAt A x a
  have hvel := funext (facetPeriodFundamentalLinear_eval A x.val a)
  rw [hvel] at h
  exact h

theorem raw_signed_half_square_moment_contraction (z w : E) (a : N) :
    (2 * Real.pi)⁻¹ * (∑ i : ↥A.indices,
      ((((2 * Real.pi * a.val i : ℝ) : ℂ) * Complex.I * z i).re * (w i).im -
       (((2 * Real.pi * a.val i : ℝ) : ℂ) * Complex.I * z i).im * (w i).re)) =
      fderiv ℝ (facetRestrictedMoment A) z w a := by
  have h := facetBookFundamental_contraction A z w a
  rw [facetBookAmbientTensorCLM_eval,facetAmbientStandardTensor] at h
  simp only [facetPeriodFundamentalLinear_eval] at h
  rwa [facetRestrictedMoment_fderiv]

variable (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "VI" => facetVertex_realIndependent_of_integerReadouts A hInt
local notation "ZA" => facetZeroNativeChartedSpace A hP VI
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt

theorem raw_same_original_group_curve_smooth (m : Mark) (x : Z) (a : N) :
    letI := ZA
    letI := HA(m)
    ContMDiff 𝓘(ℝ,ℝ) Iz ∞ (fun t : ℝ ↦ facetLevelRotation A (C(a,t)).val x) :=
  facetOriginalPeriodLineOrbit_contMDiff A hP hInt m x a

include hP hInt in
theorem raw_ambient_annihilator_tangent (x : Z) (u : E)
    (hu : ∀ w : E, fderiv ℝ (facetRestrictedMoment A) x.val w = 0 →
      (2 * Real.pi)⁻¹ * facetAmbientStandardTensor A u w = 0) :
    fderiv ℝ (facetRestrictedMoment A) x.val u = 0 := by
  have hker (w : facetLevelTangentKernel A x.val) : facetBookAmbientTensorCLM A u w.val = 0 := by
    rw [facetBookAmbientTensorCLM_eval]
    exact hu w.val (by rw [facetRestrictedMoment_fderiv]; exact w.property)
  obtain ⟨a,rfl⟩ := (facetBookAmbient_annihilates_level_iff A x.val u
    (facetAllNativeZeroJet_onto A hP VI x)).mp hker
  rw [facetRestrictedMoment_fderiv]
  exact facetPeriodFundamental_mem_levelTangent A x.val a

include hP hInt in
theorem raw_every_original_group_tangent_generated (m : Mark) (x : Z) :
    letI := HA(m)
    Surjective (mfderiv Ip Ih(m) (facetPeriodKernelMap A) (0 : N)) :=
  facetPeriodKernelMap_mfderiv_surjective A hP hInt m x

theorem raw_actual_restriction_radical_literal_projection (x : Z) (u : Ez) :
    letI := ZA
    letI := QA
    (∀ w : Ez, (2 * Real.pi)⁻¹ *
      facetAmbientStandardTensor A (mfderiv Iz Ia Inc x u) (mfderiv Iz Ia Inc x w) = 0) ↔
        mfderiv Iz Iq (Quotient.mk (facetOrbitRel A) : Z → Q) x u = 0 := by
  letI := ZA
  letI := QA
  change _ ↔ u ∈ (mfderiv Iz Iq (facetActualOrbitProject A) x).ker
  rw [← facetZeroNativeBookRadical_eq_quotientVertical A hP hInt x]
  change _ ↔ facetZeroNativeBookRestrictedBilinear A hP hInt x u = 0
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro w
    rw [zero_apply,facetZeroNativeBookRestrictedBilinear_pullback,
      facetBookAmbientTensorCLM_eval]
    exact h w
  · intro h w
    rw [← facetBookAmbientTensorCLM_eval,← facetZeroNativeBookRestrictedBilinear_pullback]
    exact DFunLike.congr_fun h w

#print axioms raw_signed_original_monomial_phase
#print axioms raw_actual_ambient_velocity
#print axioms raw_signed_half_square_moment_contraction
#print axioms raw_same_original_group_curve_smooth
#print axioms raw_ambient_annihilator_tangent
#print axioms raw_every_original_group_tangent_generated
#print axioms raw_actual_restriction_radical_literal_projection
end RawActualFacetOriginalZeroCharacteristic
