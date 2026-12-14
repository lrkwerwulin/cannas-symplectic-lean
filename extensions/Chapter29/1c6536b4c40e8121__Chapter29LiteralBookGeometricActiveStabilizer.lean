import CannasHarness.Chapter29LiteralBookGeometricClockMonomial
import CannasHarness.Chapter29LiteralBookAddCircleGeometricPeriod

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section

open Set Function Topology
open scoped BigOperators
namespace CannasHarness.Chapter29LiteralBookGeometricActiveStabilizer
open CannasHarness.Chapter29LiteralBookMarkActiveSlot
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookAddCircleGeometricPeriod
open CannasHarness.Chapter29LiteralBookGeometricClockMonomial

/-- Coordinatewise comparison of literal stock angle classes and the
actual physical complex phases. No mark is part of this map. -/
def bookGeometricUnitProductHomeo (K : Type) :
    (K → BookAddCircle) ≃ₜ (K → BookUnitPhase) :=
  Homeomorph.piCongrRight (fun _ : K => literalBookAddCircleGeometricHomeo)

theorem bookGeometricUnitProductHomeo_real {K : Type} (v : K → ℝ) :
    bookGeometricUnitProductHomeo K (literalBookStockPeriod K v) =
      fun k => bookSpherePeriodPhase (v k) :=
  funext (fun k => literalBookAddCircleGeometricHomeo_real (v k))

variable {K F : Type}
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) → ℝ)

local notation "A" => literalBookMarkActiveLabel normal bound rows q
local notation "Gₐ" => bookGeometricUnitProductHomeo A
local notation "Gₖ" => bookGeometricUnitProductHomeo K
local notation "fₐ" => literalBookActiveAddPhase normal bound rows q
local notation "fᵣ" => literalBookActiveRealMap normal bound rows q

/-- The geometric phase map uses all the actual active signed rows
and does not choose any integral basis, complement, or ordering. -/
def literalBookGeometricStabilizerMap (a : A → BookUnitPhase) : K → BookUnitPhase :=
  Gₖ (fₐ ((Gₐ).symm a))

local notation "M" => literalBookGeometricStabilizerMap normal bound rows q

theorem literalBookGeometricStabilizerMap_real (v : A → ℝ) (k : K) :
    M (fun a => bookSpherePeriodPhase (v a)) k = bookSpherePeriodPhase (fᵣ v k) := by
  rw [← bookGeometricUnitProductHomeo_real v]
  change Gₖ (fₐ ((Gₐ).symm (Gₐ (literalBookStockPeriod A v)))) k = _
  rw [(Gₐ).symm_apply_apply,← literalBookActivePhase_period,bookGeometricUnitProductHomeo_real]

/-- Exact finite signed monomial formula on arbitrary physical phases,
not just on tuples already presented with real lifts. -/
theorem literalBookGeometricStabilizerMap_monomial (u : A → BookUnitPhase) (k : K) :
    letI : Fintype A := Fintype.ofFinite A
    (M u k).val = ∏ j : A, (u j).val ^ (normal j.val.val k) := by
  letI : Fintype A := Fintype.ofFinite A
  obtain ⟨v,hv⟩ := bookGeometricPhaseFamily_real_lifts u
  rw [← funext hv,literalBookGeometricStabilizerMap_real]
  change P (fᵣ v k) = ∏ j : A, (P (v j)) ^ (normal j.val.val k)
  rw [literalBookActiveRealMap_apply]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact bookGeometricClock_monomial v (fun j : A => normal j.val.val k)

theorem literalBookGeometricStabilizerMap_continuous :
    Continuous M := by
  have hf : Continuous (fₐ : (A → BookAddCircle) → (K → BookAddCircle)) := by
    letI : Fintype A := Fintype.ofFinite A
    apply continuous_pi
    intro k
    simp only [literalBookActiveAddPhase_apply]
    apply continuous_finsetSum
    intro a _
    exact (continuous_apply a).const_smul (normal a.val.val k)
  exact (Gₖ).continuous.comp (hf.comp (Gₐ).symm.continuous)

/-- The geometric active image is compact for the actual product
topology; no prior compactness of a supplied stabilizer is used. -/
theorem literalBookGeometricStabilizerImage_compact : IsCompact (range M) := by
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have h : range (M ∘ Gₐ) = range M := by
    rw [range_comp,(range_eq_univ.mpr (Gₐ).surjective),image_univ]
  rw [← h]
  exact isCompact_range ((literalBookGeometricStabilizerMap_continuous normal bound rows q).comp (Gₐ).continuous)

#print axioms bookGeometricUnitProductHomeo_real
#print axioms literalBookGeometricStabilizerMap_real
#print axioms literalBookGeometricStabilizerMap_monomial
#print axioms literalBookGeometricStabilizerMap_continuous
#print axioms literalBookGeometricStabilizerImage_compact
end CannasHarness.Chapter29LiteralBookGeometricActiveStabilizer
