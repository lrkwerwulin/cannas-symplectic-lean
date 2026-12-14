import CannasHarness.Chapter29ActualFacetVertexIntegralBasis
import CannasHarness.Chapter29ActualFacetCompactPhaseKernel

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped BigOperators Classical
namespace CannasHarness.Chapter29ActualFacetMonomialRightInverse
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetCompactPhaseKernel

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (v : (K → ℝ) →L[ℝ] ℝ)
  (D : FacetVertexIntegralDual A v)
local notation "J" => facetPhysicalActive A v
local notation "G" => (↥A.indices → Circle)
local notation "T" => (K → Circle)

/-- The true ambient phase section supported on the original active
labels, with signed integral exponents from the true vertex dual. -/
def facetActiveMonomialSection : T →* G := by
  classical
  let f (g : T) (i : ↥A.indices) := if h : v (realRow (A.rows i.val)) = A.bounds i.val then
    ∏ k, g k ^ D.row ⟨i,h⟩ k else 1
  refine { toFun := f, map_one' := ?_, map_mul' := ?_ }
  · funext i
    simp only [f]
    split <;> simp
  · intro g h
    funext i
    simp only [Pi.mul_apply,f]
    split
    · simp [mul_zpow,Finset.prod_mul_distrib]
    · simp

theorem facetActiveMonomialSection_active (g : T) (i : J) :
    facetActiveMonomialSection A v D g i.val = ∏ k, g k ^ D.row i k := by
  simp [facetActiveMonomialSection,i.property]

theorem facetActiveMonomialSection_off (g : T) (i : ↥A.indices)
    (h : v (realRow (A.rows i.val)) ≠ A.bounds i.val) :
    facetActiveMonomialSection A v D g i = 1 := by
  simp [facetActiveMonomialSection,h]

private theorem phase_zpow_univ_sum {L : Type} (s : Finset L) (g : Circle) (c : L → ℤ) :
    g ^ (∑ i ∈ s, c i) = ∏ i ∈ s, g ^ c i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha,Finset.prod_insert ha,zpow_add,ih]

/-- The section is a right inverse of the exact preexisting signed
monomial map, not a re-labeled abstract normal map. -/
theorem facetActiveMonomialSection_rightInverse :
    RightInverse (facetActiveMonomialSection A v D) (facetPhaseNormal A) := by
  classical
  intro g
  funext k
  let s := facetActiveMonomialSection A v D g
  change (∏ i : ↥A.indices, s i ^ A.rows i.val k) = g k
  have hp : (∏ i : J, (∏ l : K, g l ^ D.row i l) ^ A.rows i.val.val k) =
      ∏ i : ↥A.indices, s i ^ A.rows i.val k := by
    refine Fintype.prod_of_injective (fun i : J ↦ i.val) Subtype.val_injective _ _ ?_ ?_
    · intro i hi
      have hn : v (realRow (A.rows i.val)) ≠ A.bounds i.val := fun hh ↦ hi ⟨⟨i,hh⟩,rfl⟩
      simp only [s,facetActiveMonomialSection_off A v D g i hn,one_zpow]
    · intro i
      rw [show s i.val = ∏ l : K, g l ^ D.row i l from facetActiveMonomialSection_active A v D g i]
  rw [← hp]
  calc
    (∏ i : J, (∏ l : K, g l ^ D.row i l) ^ A.rows i.val.val k) =
        ∏ i : J, ∏ l : K, g l ^ (D.row i l * A.rows i.val.val k) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← Finset.prod_zpow]
      simp only [zpow_mul]
    _ = ∏ l : K, ∏ i : J, g l ^ (D.row i l * A.rows i.val.val k) := Finset.prod_comm
    _ = ∏ l : K, g l ^ (if k = l then 1 else 0 : ℤ) := by
      apply Finset.prod_congr rfl
      intro l _
      rw [← phase_zpow_univ_sum,facetVertexIntegerDual_matrix A v D l k]
    _ = g k := by
      rw [Finset.prod_eq_single k]
      · simp
      · intro j _ hj
        rw [if_neg (Ne.symm hj),zpow_zero]
      · simp

theorem facetActiveMonomialSection_continuous : Continuous (facetActiveMonomialSection A v D) := by
  apply continuous_pi
  intro i
  by_cases h : v (realRow (A.rows i.val)) = A.bounds i.val
  · have he (g : T) : facetActiveMonomialSection A v D g i = ∏ k, g k ^ D.row ⟨i,h⟩ k :=
      facetActiveMonomialSection_active A v D g ⟨i,h⟩
    simp only [he]
    exact continuous_finsetProd _ (fun k _ ↦ (continuous_apply k).zpow _)
  · simp only [facetActiveMonomialSection_off A v D _ i h]
    exact continuous_const

/-- Literal group projection onto the same actual monomial kernel. -/
def facetProjectToPhaseKernel : G →* (facetPhaseNormal A).ker where
  toFun g := ⟨g / facetActiveMonomialSection A v D (facetPhaseNormal A g), by
    change facetPhaseNormal A (g / facetActiveMonomialSection A v D (facetPhaseNormal A g)) = 1
    rw [map_div,facetActiveMonomialSection_rightInverse A v D]
    exact div_self' _⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' g h := by
    apply Subtype.ext
    change (g * h) / facetActiveMonomialSection A v D (facetPhaseNormal A (g * h)) =
      (g / facetActiveMonomialSection A v D (facetPhaseNormal A g)) *
      (h / facetActiveMonomialSection A v D (facetPhaseNormal A h))
    simp only [map_mul,mul_div_mul_comm]

theorem facetProjectToPhaseKernel_val (g : G) :
    (facetProjectToPhaseKernel A v D g).val =
      g / facetActiveMonomialSection A v D (facetPhaseNormal A g) := rfl

theorem facetProjectToPhaseKernel_continuous : Continuous (facetProjectToPhaseKernel A v D) :=
  (continuous_id.div' ((facetActiveMonomialSection_continuous A v D).comp
    (facetActualPhaseNormal_continuous A))).subtype_mk _

theorem facetProjectToPhaseKernel_retract (g : (facetPhaseNormal A).ker) :
    facetProjectToPhaseKernel A v D g.val = g := by
  apply Subtype.ext
  rw [facetProjectToPhaseKernel_val,show facetPhaseNormal A g.val = 1 from g.property,map_one,div_one]

#print axioms facetActiveMonomialSection_active
#print axioms facetActiveMonomialSection_off
#print axioms facetActiveMonomialSection_rightInverse
#print axioms facetActiveMonomialSection_continuous
#print axioms facetProjectToPhaseKernel_val
#print axioms facetProjectToPhaseKernel_continuous
#print axioms facetProjectToPhaseKernel_retract
end CannasHarness.Chapter29ActualFacetMonomialRightInverse
