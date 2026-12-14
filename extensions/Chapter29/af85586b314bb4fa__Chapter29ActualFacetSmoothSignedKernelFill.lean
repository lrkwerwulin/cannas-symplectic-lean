import CannasHarness.Chapter29ActualFacetKernelInactiveTorus
import CannasHarness.Chapter29StandardCircleProductManifold

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter29ActualFacetSmoothSignedKernelFill
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetMonomialRightInverse
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29StandardCircleProductManifold

private theorem signed_stock_monomial {C : Type} [Fintype C] (d : C → ℤ) :
    letI := standardCircleProductChartedSpace C
    ContMDiff 𝓘(ℝ,CircleProductModel C) (𝓡 1) ∞ (fun x : C → Circle ↦ ∏ i, x i ^ d i) := by
  letI := standardCircleProductChartedSpace C
  refine contMDiff_finsetProd (t := Finset.univ) ?_
  intro i _
  have h := standardCircleProduct_eval_contMDiff C i
  cases d i with
  | ofNat n =>
      change ContMDiff 𝓘(ℝ,CircleProductModel C) (𝓡 1) ∞ (fun x : C → Circle ↦ x i ^ (n : ℤ))
      simpa only [zpow_natCast] using h.pow n
  | negSucc n => simpa only [zpow_negSucc] using (h.pow (n+1)).inv

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (v : (K → ℝ) →L[ℝ] ℝ)
local notation "G" => (↥A.indices → Circle)
local notation "T" => (K → Circle)
local notation "J₀" => facetPhysicalInactive A v
local notation "T₀" => (J₀ → Circle)
local notation "Ig" => 𝓘(ℝ,CircleProductModel ↥A.indices)
local notation "It" => 𝓘(ℝ,CircleProductModel K)
local notation "Is" => 𝓘(ℝ,CircleProductModel J₀)
local notation "GStock" => standardCircleProductChartedSpace ↥A.indices
local notation "TStock" => standardCircleProductChartedSpace K
local notation "SStock" => standardCircleProductChartedSpace J₀

/-- The exact original inactive label type, with its finite enumeration
from the inherited finite labels. No additional input on the kernel rank. -/
noncomputable instance facetInactiveFintype : Fintype (facetPhysicalInactive A v) :=
  Fintype.ofFinite _

/-- The true, unchanged monomial normal map is native smooth in the
exact stock charts on its ambient and target phase tori. -/
theorem facetStockPhaseNormal_contMDiff :
    letI := GStock
    letI := TStock
    ContMDiff Ig It ∞ (facetPhaseNormal A : G → T) := by
  letI := GStock
  letI := TStock
  apply standardCircleProduct_contMDiff_of_coords K
  intro k
  change ContMDiff Ig (𝓡 1) ∞ (fun x : G ↦ ∏ i : ↥A.indices, x i ^ A.rows i.val k)
  exact signed_stock_monomial (fun i : ↥A.indices ↦ A.rows i.val k)

/-- Genuine stock smoothness of the exact inactive-extension map; the
active coordinates are constant and the others really are projections. -/
theorem facetExtendInactivePhases_contMDiff :
    letI := SStock
    letI := GStock
    ContMDiff Is Ig ∞ (facetExtendInactivePhases A v : T₀ → G) := by
  letI := SStock
  letI := GStock
  apply standardCircleProduct_contMDiff_of_coords ↥A.indices
  intro i
  by_cases hi : v (realRow (A.rows i.val)) ≠ A.bounds i.val
  · have h : (fun x : T₀ ↦ facetExtendInactivePhases A v x i) = fun x ↦ x ⟨i,hi⟩ :=
      funext (fun x ↦ facetExtendInactivePhases_apply A v x ⟨i,hi⟩)
    rw [h]
    exact standardCircleProduct_eval_contMDiff J₀ ⟨i,hi⟩
  · have h : (fun x : T₀ ↦ facetExtendInactivePhases A v x i) = fun _ ↦ 1 := by
      funext x
      classical
      change (if h : v (realRow (A.rows i.val)) ≠ A.bounds i.val then x ⟨i,h⟩ else 1) = 1
      exact dif_neg hi
    rw [h]
    exact contMDiff_const

variable (D : FacetVertexIntegralDual A v)

/-- The real section of the exact normal phase map, with signed powers
of the integral dual rows and literal one away from the active family. -/
theorem facetActiveMonomialSection_contMDiff :
    letI := TStock
    letI := GStock
    ContMDiff It Ig ∞ (facetActiveMonomialSection A v D : T → G) := by
  letI := TStock
  letI := GStock
  apply standardCircleProduct_contMDiff_of_coords ↥A.indices
  intro i
  by_cases hi : v (realRow (A.rows i.val)) = A.bounds i.val
  · let j : facetPhysicalActive A v := ⟨i,hi⟩
    have h : (fun x : T ↦ facetActiveMonomialSection A v D x i) =
        (fun x : T ↦ ∏ k, x k ^ D.row j k) :=
      funext (fun x ↦ facetActiveMonomialSection_active A v D x j)
    rw [h]
    exact signed_stock_monomial (D.row j)
  · have h : (fun x : T ↦ facetActiveMonomialSection A v D x i) = fun _ ↦ 1 :=
      funext (fun x ↦ facetActiveMonomialSection_off A v D x i hi)
    rw [h]
    exact contMDiff_const

/-- The genuine inverse-coordinate formula, read in the original ambient
phase torus, is smooth before any Lie atlas is put on the kernel. It
uses the already-verified correction by the same signed monomial section. -/
theorem facetKernelSignedFill_contMDiff :
    letI := SStock
    letI := GStock
    ContMDiff Is Ig ∞ (fun x : T₀ ↦ ((facetKernelInactiveTorusEquiv A v D).symm x).val) := by
  letI := SStock
  letI := GStock
  letI := TStock
  letI := standardCircleProductLieGroup ↥A.indices
  have hE := facetExtendInactivePhases_contMDiff A v
  have hC := (facetActiveMonomialSection_contMDiff A v D).comp
    ((facetStockPhaseNormal_contMDiff A).comp hE)
  have hz := hE.div hC
  have he : (fun x : T₀ ↦ ((facetKernelInactiveTorusEquiv A v D).symm x).val) =
      (fun x : T₀ ↦ facetExtendInactivePhases A v x /
        facetActiveMonomialSection A v D (facetPhaseNormal A (facetExtendInactivePhases A v x))) :=
    funext (facetKernelInactiveTorusEquiv_symm_val A v D)
  rw [he]
  exact hz

#print axioms facetStockPhaseNormal_contMDiff
#print axioms facetExtendInactivePhases_contMDiff
#print axioms facetActiveMonomialSection_contMDiff
#print axioms facetKernelSignedFill_contMDiff
end CannasHarness.Chapter29ActualFacetSmoothSignedKernelFill
