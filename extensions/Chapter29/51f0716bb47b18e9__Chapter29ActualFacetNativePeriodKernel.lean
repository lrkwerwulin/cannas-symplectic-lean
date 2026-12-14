import CannasHarness.Chapter29ActualFacetKernelOriginalLieAtlas
import CannasHarness.Chapter29ActualFacetNativeRestrictedMoment

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetNativePeriodKernel
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualFacetKernelOriginalLieAtlas

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)

local notation "N" => facetNormalKernel A
local notation "H" => (facetPhaseNormal A).ker
local notation "Ip" => 𝓘(ℝ,N)

/-- Each genuine real normal-kernel vector exponentiates, with
period-one convention, into exactly the original monomial kernel.
This uses all original normal columns, including their signed powers. -/
def facetPeriodKernelMap (a : N) : H :=
  ⟨fun i ↦ Circle.exp ((2 * Real.pi) * a.val i), by
    funext k
    let s : ↥A.indices → ℝ := fun i ↦ (2 * Real.pi) * a.val i
    have hsum (F : Finset ↥A.indices) :
        (∏ i ∈ F, (Circle.exp (s i)) ^ (A.rows i.val k)) =
          Circle.exp (∑ i ∈ F, (A.rows i.val k : ℝ) * s i) := by
      classical
      induction F using Finset.induction_on with
      | empty => simp
      | @insert i F hi hF =>
        rw [Finset.prod_insert hi,Finset.sum_insert hi,hF,Circle.exp_add,
          Circle.exp_intCast_mul (s i) (A.rows i.val k)]
    change (∏ i, (Circle.exp (s i)) ^ (A.rows i.val k)) = 1
    rw [hsum Finset.univ]
    have ha : (∑ i, a.val i * (A.rows i.val k : ℝ)) = 0 := by
      have hh : facetRealNormalLinear A a.val = 0 := a.property
      have h := congrFun hh k
      change (∑ i, a.val i • realRow (A.rows i.val)) k = 0 at h
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,realRow] using h
    have hmul : (∑ i, (A.rows i.val k : ℝ) * s i) =
        (2 * Real.pi) * ∑ i, a.val i * (A.rows i.val k : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ ↦ by dsimp [s]; ring)
    rw [hmul,ha,mul_zero,Circle.exp_zero]⟩

@[simp] theorem facetPeriodKernelMap_apply (a : N) (i : ↥A.indices) :
    (facetPeriodKernelMap A a).val i = Circle.exp ((2 * Real.pi) * a.val i) := rfl

@[simp] theorem facetPeriodKernelMap_zero : facetPeriodKernelMap A 0 = (1 : H) := by
  apply Subtype.ext
  funext i
  change Circle.exp ((2 * Real.pi) * (0 : ℝ)) = 1
  rw [mul_zero,Circle.exp_zero]

theorem facetPeriodKernelMap_add (a b : N) :
    facetPeriodKernelMap A (a + b) = facetPeriodKernelMap A a * facetPeriodKernelMap A b := by
  apply Subtype.ext
  funext i
  change Circle.exp ((2 * Real.pi) * (a.val i + b.val i)) =
    Circle.exp ((2 * Real.pi) * a.val i) * Circle.exp ((2 * Real.pi) * b.val i)
  rw [mul_add,Circle.exp_add]

variable (v : (K → ℝ) →L[ℝ] ℝ) (D : FacetVertexIntegralDual A v)
local notation "J" => facetPhysicalInactive A v
local notation "G₀" => (J → Circle)
local notation "E₀" => CircleProductModel J
local notation "Ih" => 𝓘(ℝ,E₀)
local notation "HA" => facetKernelNativeChartedSpace A v D
local notation "Stock" => standardCircleProductChartedSpace J
local notation "F" => facetKernelNativeDiffeomorph A v D

/-- Smooth into the transported atlas on the literal original H,
by its actual inactive coordinates and the true analytic stock circle exp. -/
theorem facetPeriodKernelMap_contMDiff :
    letI := HA
    ContMDiff Ip Ih ∞ (facetPeriodKernelMap A) := by
  letI := HA
  letI := Stock
  let g : N → G₀ := fun a i ↦ Circle.exp ((2 * Real.pi) * a.val i.val)
  have hg : ContMDiff Ip Ih ∞ g := by
    apply standardCircleProduct_contMDiff_of_coords J Ip g
    intro i
    let L : N →L[ℝ] ℝ := (2 * Real.pi) • ((ContinuousLinearMap.proj i.val).comp (facetNormalKernel A).subtypeL)
    exact (contMDiff_circleExp (m := ∞)).comp L.contDiff.contMDiff
  have heq : (F).symm ∘ g = facetPeriodKernelMap A := by
    funext a
    exact (F).symm_apply_apply (facetPeriodKernelMap A a)
  rw [← heq]
  exact (F).symm.contMDiff.comp hg

/-- The actual one-parameter subgroup for any literal real normal-kernel vector. -/
def facetPeriodKernelLine (a : N) (t : ℝ) : H := facetPeriodKernelMap A (t • a)

theorem facetPeriodKernelLine_add (a : N) (t s : ℝ) :
    facetPeriodKernelLine A a (t + s) =
      facetPeriodKernelLine A a t * facetPeriodKernelLine A a s := by
  simp only [facetPeriodKernelLine,add_smul,facetPeriodKernelMap_add]

theorem facetPeriodKernelLine_contMDiff (a : N) :
    letI := HA
    ContMDiff 𝓘(ℝ,ℝ) Ih ∞ (facetPeriodKernelLine A a) := by
  letI := HA
  exact (facetPeriodKernelMap_contMDiff A v D).comp
    (ContinuousLinearMap.toSpanSingleton ℝ a).contDiff.contMDiff

#print axioms facetPeriodKernelMap
#print axioms facetPeriodKernelMap_zero
#print axioms facetPeriodKernelMap_add
#print axioms facetPeriodKernelMap_contMDiff
#print axioms facetPeriodKernelLine_add
#print axioms facetPeriodKernelLine_contMDiff
end CannasHarness.Chapter29ActualFacetNativePeriodKernel
