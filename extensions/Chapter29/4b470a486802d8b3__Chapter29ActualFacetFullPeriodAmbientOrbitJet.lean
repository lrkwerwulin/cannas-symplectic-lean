import CannasHarness.Chapter29ActualFacetFullPhaseNormalJet
import CannasHarness.Chapter29ActualFacetStockTorusJointRotation
import CannasHarness.Chapter29ActualFacetOriginalResidualTorusDescends
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section

open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetFullPeriodAmbientOrbitJet
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroSmoothInclusion
open CannasHarness.Chapter29ActualFacetStockTorusJointRotation
open CannasHarness.Chapter29ActualFacetOriginalResidualTorusDescends
open CannasHarness.Chapter29ActualFacetFullPhaseNormalJet

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "Z" => facetLevel A
local notation "Vg" => (↥A.indices → ℝ)
local notation "G" => (↥A.indices → Circle)
local notation "Eg" => CircleProductModel ↥A.indices
local notation "Eamb" => (↥A.indices → ℂ)
local notation "Ez" => facetZeroModel A
local notation "Ga" => standardCircleProductChartedSpace ↥A.indices
local notation "Ivg" => 𝓘(ℝ,Vg)
local notation "Ig" => 𝓘(ℝ,Eg)
local notation "Ia" => 𝓘(ℝ,Eamb)
local notation "Iz" => 𝓘(ℝ,Ez)
local notation "eg" => (actualStockPeriodExp (K := ↥A.indices))
local notation "Jg" => facetStockPeriodLieEquiv ↥A.indices
local notation "Inc" => facetZeroAmbientInclusion A
local notation "jG" => (fun g : G ↦ fun i ↦ (g i : ℂ))

/-- The actual zero-level orbit map in the genuine period parameters
of the entire original coordinate torus, not a replacement level. -/
def facetActualStockPeriodLevelOrbit (z : Z) (a : Vg) : Z :=
  facetLevelRotation A (eg a) z

local notation "Orb" => facetActualStockPeriodLevelOrbit A

theorem facetActualStockPeriodLevelOrbit_zero (z : Z) : Orb z 0 = z := by
  change facetLevelRotation A (eg 0) z = z
  rw [actualStockPeriodExp_zero,facetActualStockLevelRotation_one]

/-- The literal candidate velocity is calibrated in the real book units
on every original coordinate, with no normal-kernel restriction. -/
def facetActualStockPeriodAmbientVelocity (z : Eamb) (a : Vg) : Eamb :=
  fun i ↦ (((2 * Real.pi * a i : ℝ) : ℂ) * Complex.I) * z i

local notation "Vel" => facetActualStockPeriodAmbientVelocity A

private def phaseMulAtPoint (z : Eamb) : Eamb →L[ℝ] Eamb :=
  ContinuousLinearMap.pi fun i ↦
    ((ContinuousLinearMap.mul ℂ ℂ (z i)).restrictScalars ℝ).comp (ContinuousLinearMap.proj i)

variable (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "hV" => facetVertex_realIndependent_of_integerReadouts A hInt
local notation "ZA" => facetZeroNativeChartedSpace A hP hV

theorem facetActualStockPeriodLevelOrbit_contMDiff (z : Z) :
    letI := ZA
    ContMDiff Ivg Iz ∞ (Orb z) := by
  letI := ZA
  letI := Ga
  let f : G → Z → Z := facetLevelRotation A
  have h : ContMDiff ((Ig).prod Iz) Iz ∞ (uncurry f) :=
    facetStockTorusJointRotation_contMDiff A hP hV
  have hF : ContMDiff Ig Iz ∞ (fun g : G ↦ f g z) :=
    ContMDiff.curry_left (f := f) h (y := z)
  exact hF.comp (actualStockPeriodExp_native_smooth (K := ↥A.indices))

def facetActualStockPeriodLevelOrbitJet (z : Z) : Vg →L[ℝ] Ez :=
  letI := ZA
  mfderiv Ivg Iz (Orb z) 0

local notation "D" => facetActualStockPeriodLevelOrbitJet A hP hInt

/-- The actual inclusion takes the true level tangent velocity to the
positive 2πi ambient coordinate velocity, for all real parameters. -/
theorem facetActualStockPeriodLevelOrbit_ambientJet (z : Z) (a : Vg) :
    letI := ZA
    (mfderiv Iz Ia Inc z : Ez →L[ℝ] Eamb) (D z a) = Vel z.val a := by
  letI := ZA
  letI := Ga
  let L : Eg →L[ℝ] Eamb := mfderiv Ig Ia jG 1
  let E : Vg →L[ℝ] Eg := (Jg).toContinuousLinearMap
  let M : Eamb →L[ℝ] Eamb := phaseMulAtPoint A z.val
  have hOrb := ((facetActualStockPeriodLevelOrbit_contMDiff A hP hInt z) 0).mdifferentiableAt (by simp)
  have hInc := ((facetZeroAmbientInclusion_contMDiff A hP hV) z).mdifferentiableAt (by simp)
  have hL := mfderiv_comp_apply_of_eq (x := (0 : Vg)) hInc hOrb
    (facetActualStockPeriodLevelOrbit_zero A z) a
  have hExp : HasMFDerivAt Ivg Ig eg 0 E :=
    ((actualStockPeriodExp_native_smooth (K := ↥A.indices) 0).mdifferentiableAt (by simp)).hasMFDerivAt
  have hCo : HasMFDerivAt Ig Ia jG (eg 0) L := by
    rw [actualStockPeriodExp_zero]
    exact (((standardCircleProduct_complex_coe_contMDiff ↥A.indices) 1).mdifferentiableAt (by simp)).hasMFDerivAt
  have hM : HasMFDerivAt Ia Ia M ((jG ∘ eg) 0) M := M.hasFDerivAt.hasMFDerivAt
  have hR : HasMFDerivAt Ivg Ia (M ∘ (jG ∘ eg)) 0 (M.comp (L.comp E)) :=
    hM.comp (0 : Vg) (hCo.comp (0 : Vg) hExp)
  have hEq : Inc ∘ Orb z = M ∘ (jG ∘ eg) := by
    funext u i
    change (eg u i : ℂ) * z.val i = z.val i * (eg u i : ℂ)
    exact mul_comm _ _
  rw [hEq] at hL
  have hr := DFunLike.congr_fun hR.mfderiv a
  change (mfderiv Ivg Ia (M ∘ (jG ∘ eg)) 0) a = M (L (Jg a)) at hr
  have hc := facetStockPeriodLieEquiv_complex ↥A.indices a
  change L (Jg a) = fun i ↦ ((2 * Real.pi * a i : ℝ) : ℂ) * Complex.I at hc
  have hm : M (L (Jg a)) = Vel z.val a := by
    rw [hc]
    funext i
    change z.val i * ((((2 * Real.pi * a i : ℝ) : ℂ) * Complex.I)) = _
    exact mul_comm _ _
  exact hL.symm.trans (hr.trans hm)

#print axioms facetActualStockPeriodLevelOrbit_zero
#print axioms facetActualStockPeriodLevelOrbit_contMDiff
#print axioms facetActualStockPeriodLevelOrbit_ambientJet
end CannasHarness.Chapter29ActualFacetFullPeriodAmbientOrbitJet
