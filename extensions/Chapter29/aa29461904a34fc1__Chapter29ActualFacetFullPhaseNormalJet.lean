import CannasHarness.Chapter28ActualStockPeriodExponentialJet
import CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
import CannasHarness.Chapter29ActualFacetSmoothSignedKernelFill

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section

open Set Function
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter29ActualFacetFullPhaseNormalJet
open CannasHarness.Chapter28ActualExponentialPhaseLog
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetSmoothSignedKernelFill

/-- The period-one real coordinate system is exactly the derivative of
the genuine stock exponential, not an independent Lie basis. -/
def facetStockPeriodLieEquiv (C : Type) [Fintype C] : (C → ℝ) ≃L[ℝ] CircleProductModel C :=
  (LinearEquiv.ofBijective (actualStockPeriodExponentialJet (K := C)).toLinearMap
    actualStockPeriodExponentialJet_bijective).toContinuousLinearEquiv

theorem facetStockPeriodLieEquiv_apply (C : Type) [Fintype C] (u : C → ℝ) :
    facetStockPeriodLieEquiv C u = actualStockPeriodExponentialJet u := rfl

theorem facetStockPeriodLieEquiv_complex (C : Type) [Fintype C] (u : C → ℝ) :
    letI := standardCircleProductChartedSpace C
    (mfderiv 𝓘(ℝ,CircleProductModel C) 𝓘(ℝ,C → ℂ)
      (fun g : C → Circle ↦ fun i ↦ (g i : ℂ)) 1) (facetStockPeriodLieEquiv C u) =
      fun i ↦ ((2 * Real.pi * u i : ℝ) : ℂ) * Complex.I :=
  actualStockPeriodExponentialJet_complex u

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "G" => (↥A.indices → Circle)
local notation "T" => (K → Circle)
local notation "Vg" => (↥A.indices → ℝ)
local notation "Vt" => (K → ℝ)
local notation "Eg" => CircleProductModel ↥A.indices
local notation "Et" => CircleProductModel K
local notation "Ga" => standardCircleProductChartedSpace ↥A.indices
local notation "Ta" => standardCircleProductChartedSpace K
local notation "Ig" => 𝓘(ℝ,Eg)
local notation "It" => 𝓘(ℝ,Et)
local notation "Ivg" => 𝓘(ℝ,Vg)
local notation "Ivt" => 𝓘(ℝ,Vt)
local notation "Jg" => facetStockPeriodLieEquiv ↥A.indices
local notation "Jt" => facetStockPeriodLieEquiv K
local notation "eg" => (actualStockPeriodExp (K := ↥A.indices))
local notation "et" => (actualStockPeriodExp (K := K))
local notation "b" => facetPhaseNormal A

def facetRealNormalCLM : Vg →L[ℝ] Vt := (facetRealNormalLinear A).toContinuousLinearMap

local notation "B" => facetRealNormalCLM A

/-- This is the exact positive 2π exponential and the original signed
monomial map of ALL coordinates, not just kernel directions. -/
theorem facetPhaseNormal_bookPeriodExp (a : Vg) :
    b (eg a) = et (B a) := by
  classical
  funext k
  let q (i : ↥A.indices) := (2 * Real.pi) * a i
  have hp (F : Finset ↥A.indices) :
      (∏ i ∈ F, (Circle.exp (q i)) ^ A.rows i.val k) =
        Circle.exp (∑ i ∈ F, (A.rows i.val k : ℝ) * q i) := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert i F hi hF =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,hF,Circle.exp_add,
        Circle.exp_intCast_mul (q i) (A.rows i.val k)]
  change (∏ i, (Circle.exp (q i)) ^ A.rows i.val k) = Circle.exp ((2 * Real.pi) * (B a) k)
  rw [hp Finset.univ]
  congr 1
  change (∑ i, (A.rows i.val k : ℝ) * q i) = (2 * Real.pi) *
    (∑ i, a i • realRow (A.rows i.val)) k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, realRow, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ by dsimp [q]; ring)

 /-- Literal native derivative of the unchanged smooth phase normal map,
 in the actual two period-one frames. -/
theorem facetPhaseNormal_bookPeriod_mfderiv (a : Vg) :
    letI := Ga
    letI := Ta
    (mfderiv Ig It (b : G → T) 1 : Eg →L[ℝ] Et) (Jg a) = Jt (B a) := by
  letI := Ga
  letI := Ta
  have hg : MDifferentiableAt Ivg Ig eg 0 :=
    (actualStockPeriodExp_native_smooth (K := ↥A.indices) 0).mdifferentiableAt (by simp)
  have ht : MDifferentiableAt Ivt It et 0 :=
    (actualStockPeriodExp_native_smooth (K := K) 0).mdifferentiableAt (by simp)
  have hb : MDifferentiableAt Ig It (b : G → T) 1 :=
    (facetStockPhaseNormal_contMDiff A 1).mdifferentiableAt (by simp)
  have hB : HasMFDerivAt Ivg Ivt B 0 B := (B).hasFDerivAt.hasMFDerivAt
  have hL := mfderiv_comp_apply_of_eq (x := (0 : Vg)) hb hg actualStockPeriodExp_zero a
  have hR := mfderiv_comp_apply_of_eq (x := (0 : Vg)) ht hB.mdifferentiableAt (map_zero (B)) a
  have H : (b : G → T) ∘ eg = et ∘ B := funext (facetPhaseNormal_bookPeriodExp A)
  rw [H] at hL
  change (mfderiv Ivg It (et ∘ B) 0) a =
    (mfderiv Ig It (b : G → T) 1 : Eg →L[ℝ] Et) (Jg a) at hL
  have hB' : (mfderiv Ivg Ivt B 0 : Vg →L[ℝ] Vt) = B := hB.mfderiv
  rw [hB'] at hR
  exact hL.symm.trans hR

/-- All native Lie vectors are covered: this is the actual conjugated
linear map, not a statement about single-coordinate circles alone. -/
theorem facetPhaseNormal_full_native_jet (u : Eg) :
    letI := Ga
    letI := Ta
    (mfderiv Ig It (b : G → T) 1 : Eg →L[ℝ] Et) u = Jt (B ((Jg).symm u)) := by
  letI := Ga
  letI := Ta
  have h := facetPhaseNormal_bookPeriod_mfderiv A ((Jg).symm u)
  exact (congrArg (mfderiv Ig It (b : G → T) 1 : Eg →L[ℝ] Et) ((Jg).apply_symm_apply u)).symm.trans h

#print axioms facetStockPeriodLieEquiv_apply
#print axioms facetStockPeriodLieEquiv_complex
#print axioms facetPhaseNormal_bookPeriodExp
#print axioms facetPhaseNormal_bookPeriod_mfderiv
#print axioms facetPhaseNormal_full_native_jet
end CannasHarness.Chapter29ActualFacetFullPhaseNormalJet
