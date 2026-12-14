import CannasHarness.Chapter29ActualFacetOriginalResidualGeneratorTransport

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped ContDiff Manifold BigOperators
namespace RawActualFacetOriginalResidualGenerator
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalResidualTorusDescends
open CannasHarness.Chapter29ActualFacetFullPhaseNormalJet
open CannasHarness.Chapter29ActualFacetFullPeriodAmbientOrbitJet
open CannasHarness.Chapter29ActualFacetOriginalResidualGeneratorTransport

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "G" => (↥A.indices → Circle)
local notation "T" => (K → Circle)
local notation "Z" => facetLevel A
local notation "Q" => Quotient (facetOrbitRel A)
local notation "Vg" => (↥A.indices → ℝ)
local notation "Vt" => (K → ℝ)
local notation "Eg" => CircleProductModel ↥A.indices
local notation "Et" => CircleProductModel K
local notation "Eamb" => (↥A.indices → ℂ)
local notation "Ez" => facetZeroModel A
local notation "Ered" => (K → ℂ)
local notation "Ig" => 𝓘(ℝ,Eg)
local notation "It" => 𝓘(ℝ,Et)
local notation "Ia" => 𝓘(ℝ,Eamb)
local notation "Iz" => 𝓘(ℝ,Ez)
local notation "Iq" => 𝓘(ℝ,Ered)
local notation "Ga" => standardCircleProductChartedSpace ↥A.indices
local notation "Ta" => standardCircleProductChartedSpace K
local notation "ZA" => facetZeroNativeChartedSpace A hP (facetVertex_realIndependent_of_integerReadouts A hInt)
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt
local notation "Ares" => facetActualResidualRotation A hP hInt
local notation "π" => (Quotient.mk (facetOrbitRel A) : Z → Q)
local notation "j" => (Subtype.val : Z → Eamb)
local notation "Jg" => facetStockPeriodLieEquiv ↥A.indices
local notation "Jt" => facetStockPeriodLieEquiv K
local notation "N(" a ")" => (∑ i : ↥A.indices, (a : Vg) i • realRow (A.rows i.val))
local notation "X" => facetActualResidualNativeGenerator A hP hInt
local notation "D" => facetActualStockPeriodLevelOrbitJet A hP hInt

theorem raw_full_signed_monomial_exponential (a : Vg) :
    (fun k : K ↦ ∏ i : ↥A.indices, (Circle.exp (2 * Real.pi * a i)) ^ A.rows i.val k) =
      fun k ↦ Circle.exp (2 * Real.pi * N(a) k) :=
  facetPhaseNormal_bookPeriodExp A a

theorem raw_full_native_normal_jet (u : Eg) :
    letI := Ga
    letI := Ta
    (mfderiv Ig It (fun g : G ↦ fun k : K ↦ ∏ i : ↥A.indices, g i ^ A.rows i.val k) 1 :
      Eg →L[ℝ] Et) u = Jt (N((Jg).symm u)) :=
  facetPhaseNormal_full_native_jet A u

theorem raw_phase_ambient_jet_positive_two_pi (u : Vt) :
    letI := Ta
    (mfderiv It 𝓘(ℝ,K → ℂ) (fun t : T ↦ fun k ↦ (t k : ℂ)) 1) (Jt u) =
      fun k ↦ ((2 * Real.pi * u k : ℝ) : ℂ) * Complex.I :=
  facetStockPeriodLieEquiv_complex K u

theorem raw_full_native_residual_orbit_is_smooth (q : Q) :
    letI := Ta
    letI := QA
    ContMDiff It Iq ∞ (fun t : T ↦ Ares t q) :=
  facetActualResidualOrbitMap_contMDiff A hP hInt q

theorem raw_original_full_level_ambient_velocity (z : Z) (a : Vg) :
    letI := ZA
    (mfderiv Iz Ia j z : Ez →L[ℝ] Eamb) (D z a) =
      fun i ↦ ((2 * Real.pi * a i : ℝ) : ℂ) * Complex.I * z.val i :=
  facetActualStockPeriodLevelOrbit_ambientJet A hP hInt z a

theorem raw_native_residual_generator_actual_projection (z : Z) (a : Vg) :
    letI := Ta
    letI := ZA
    letI := QA
    (mfderiv It Iq (fun t : T ↦ Ares t (π z)) 1 : Et →L[ℝ] Ered) (Jt (N(a))) =
      (mfderiv Iz Iq π z : Ez →L[ℝ] Ered) (D z a) :=
  facetActualResidualNativeGenerator_project A hP hInt z a

theorem raw_every_native_Lie_vector_has_a_true_full_lift (z : Z) :
    letI := Ta
    letI := ZA
    letI := QA
    ∀ u : TangentSpace It (1 : T), ∃ a : Vg,
      Jt (N(a)) = u ∧
      (mfderiv It Iq (fun t : T ↦ Ares t (π z)) 1 : Et →L[ℝ] Ered) u =
        (mfderiv Iz Iq π z : Ez →L[ℝ] Ered) (D z a) ∧
      (mfderiv Iz Ia j z : Ez →L[ℝ] Eamb) (D z a) =
        fun i ↦ ((2 * Real.pi * a i : ℝ) : ℂ) * Complex.I * z.val i :=
  facetActualResidualNativeGenerator_allLieLift A hP hInt z

#print axioms raw_full_signed_monomial_exponential
#print axioms raw_full_native_normal_jet
#print axioms raw_phase_ambient_jet_positive_two_pi
#print axioms raw_full_native_residual_orbit_is_smooth
#print axioms raw_original_full_level_ambient_velocity
#print axioms raw_native_residual_generator_actual_projection
#print axioms raw_every_native_Lie_vector_has_a_true_full_lift
end RawActualFacetOriginalResidualGenerator
