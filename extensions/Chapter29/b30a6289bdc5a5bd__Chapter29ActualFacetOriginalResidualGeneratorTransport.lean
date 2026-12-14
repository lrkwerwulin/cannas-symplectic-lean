import CannasHarness.Chapter29ActualFacetFullPeriodAmbientOrbitJet
import CannasHarness.Chapter29ActualFacetOriginalResidualTorusSmooth
import CannasHarness.Chapter29ActualFacetOriginalZeroCharacteristic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section

open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetOriginalResidualGeneratorTransport
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroSmoothInclusion
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSmooth
open CannasHarness.Chapter29ActualFacetOriginalZeroCharacteristic
open CannasHarness.Chapter29ActualFacetOriginalResidualTorusDescends
open CannasHarness.Chapter29ActualFacetOriginalResidualTorusSmooth
open CannasHarness.Chapter29ActualFacetFullPhaseNormalJet
open CannasHarness.Chapter29ActualFacetFullPeriodAmbientOrbitJet

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "Z" => facetLevel A
local notation "Q" => facetQuotient A
local notation "T" => (K → Circle)
local notation "Vg" => (↥A.indices → ℝ)
local notation "Vt" => (K → ℝ)
local notation "Et" => CircleProductModel K
local notation "Eamb" => (↥A.indices → ℂ)
local notation "Ez" => facetZeroModel A
local notation "Ered" => (K → ℂ)
local notation "Ivg" => 𝓘(ℝ,Vg)
local notation "Ivt" => 𝓘(ℝ,Vt)
local notation "It" => 𝓘(ℝ,Et)
local notation "Ia" => 𝓘(ℝ,Eamb)
local notation "Iz" => 𝓘(ℝ,Ez)
local notation "Iq" => 𝓘(ℝ,Ered)
local notation "Ta" => standardCircleProductChartedSpace K
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt
local notation "ZA" => facetZeroNativeChartedSpace A hP (facetVertex_realIndependent_of_integerReadouts A hInt)
local notation "Ares" => facetActualResidualRotation A hP hInt
local notation "π" => facetActualOrbitProject A
local notation "Inc" => facetZeroAmbientInclusion A
local notation "Jt" => facetStockPeriodLieEquiv K
local notation "B" => facetRealNormalCLM A
local notation "et" => (actualStockPeriodExp (K := K))
local notation "Orb" => facetActualStockPeriodLevelOrbit A
local notation "D" => facetActualStockPeriodLevelOrbitJet A hP hInt
local notation "Vel" => facetActualStockPeriodAmbientVelocity A

theorem facetActualResidualOrbitMap_contMDiff (q : Q) :
    letI := Ta
    letI := QA
    ContMDiff It Iq ∞ (fun t : T ↦ Ares t q) := by
  letI := Ta
  letI := QA
  let f : T → Q → Q := Ares
  have h : ContMDiff ((It).prod Iq) Iq ∞ (uncurry f) :=
    facetActualResidualRotation_contMDiff A hP hInt
  exact ContMDiff.curry_left (f := f) h (y := q)

/-- The native generator of the actual residual action, defined at the
identity of the stock torus, in its entire native tangent model. -/
def facetActualResidualNativeGenerator (q : Q) : Et →L[ℝ] Ered :=
  letI := Ta
  letI := QA
  mfderiv It Iq (fun t : T ↦ Ares t q) 1

local notation "X" => facetActualResidualNativeGenerator A hP hInt

/-- The actual orbit curves commute with the monomial projection and
the original reduction map, for all period parameters at once. -/
theorem facetActualResidualOrbit_period_commutes (z : Z) (a : Vg) :
    Ares (et (B a)) (π z) = π (Orb z a) := by
  rw [← facetPhaseNormal_bookPeriodExp A a]
  exact facetActualResidualRotation_project A hP hInt _ z

/-- The actual native operator at the residual unit, evaluated in the
genuine period-one Lie frame, is the original projected orbit velocity. -/
theorem facetActualResidualNativeGenerator_project (z : Z) (a : Vg) :
    letI := ZA
    letI := QA
    X (π z) (Jt (B a)) = (mfderiv Iz Iq π z : Ez →L[ℝ] Ered) (D z a) := by
  letI := Ta
  letI := ZA
  letI := QA
  let E : Vt →L[ℝ] Et := (Jt).toContinuousLinearMap
  let res : T → Q := fun t ↦ Ares t (π z)
  let dπ : Ez →L[ℝ] Ered := mfderiv Iz Iq π z
  have hb : HasMFDerivAt Ivg Ivt B 0 B := (B).hasFDerivAt.hasMFDerivAt
  have he : HasMFDerivAt Ivt It et (B 0) E := by
    rw [map_zero]
    exact ((actualStockPeriodExp_native_smooth (K := K) 0).mdifferentiableAt (by simp)).hasMFDerivAt
  have hl : HasMFDerivAt It Iq res ((et ∘ B) 0) (X (π z)) := by
    rw [Function.comp_apply,map_zero,actualStockPeriodExp_zero]
    exact ((facetActualResidualOrbitMap_contMDiff A hP hInt (π z) 1).mdifferentiableAt (by simp)).hasMFDerivAt
  have hd : HasMFDerivAt Ivg Iz (Orb z) 0 (D z) :=
    (((facetActualStockPeriodLevelOrbit_contMDiff A hP hInt z) 0).mdifferentiableAt (by simp)).hasMFDerivAt
  have hp : HasMFDerivAt Iz Iq π (Orb z 0) dπ := by
    rw [facetActualStockPeriodLevelOrbit_zero A z]
    exact (((facetActualOrbitProject_contMDiff A hP hInt) z).mdifferentiableAt (by simp)).hasMFDerivAt
  have hc : res ∘ (et ∘ B) = π ∘ Orb z :=
    funext (facetActualResidualOrbit_period_commutes A hP hInt z)
  have hL := (hl.comp (0 : Vg) (he.comp (0 : Vg) hb)).mfderiv
  have hR := (hp.comp (0 : Vg) hd).mfderiv
  rw [hc] at hL
  exact DFunLike.congr_fun (hL.symm.trans hR) a

/-- Every native residual identity tangent vector has a simultaneous
real normal lift and the two genuine tangent readouts, without a
separate global fixed vertex or an extra nonemptiness assumption. -/
theorem facetActualResidualNativeGenerator_allLieLift (z : Z) (u : Et) :
    letI := ZA
    letI := QA
    ∃ a : Vg, Jt (B a) = u ∧
      X (π z) u = (mfderiv Iz Iq π z : Ez →L[ℝ] Ered) (D z a) ∧
      (mfderiv Iz Ia Inc z : Ez →L[ℝ] Eamb) (D z a) = Vel z.val a := by
  letI := ZA
  letI := QA
  let m := facetQuotientActualMarkAt A hP hInt (π z)
  obtain ⟨a,ha⟩ := facetRealNormalLinear_onto_of_vertex A m ((Jt).symm u)
  have hN : B a = (Jt).symm u := ha
  have hu : Jt (B a) = u := (congrArg Jt hN).trans ((Jt).apply_symm_apply u)
  refine ⟨a,hu,?_,facetActualStockPeriodLevelOrbit_ambientJet A hP hInt z a⟩
  exact (congrArg (X (π z)) hu.symm).trans (facetActualResidualNativeGenerator_project A hP hInt z a)

#print axioms facetActualResidualOrbitMap_contMDiff
#print axioms facetActualResidualNativeGenerator
#print axioms facetActualResidualOrbit_period_commutes
#print axioms facetActualResidualNativeGenerator_project
#print axioms facetActualResidualNativeGenerator_allLieLift
end CannasHarness.Chapter29ActualFacetOriginalResidualGeneratorTransport
